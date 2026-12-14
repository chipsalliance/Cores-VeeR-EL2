# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Antmicro <www.antmicro.com>

import math
import random
from bisect import bisect_left, bisect_right

import cocotb
from axi_agent import (
    AxiReadTransaction,
    AxiTransaction,
    AxiTransactionType,
    AxiWriteTransaction,
)
from cocotb.handle import ModifiableObject
from cocotb.triggers import ClockCycles, FallingEdge, with_timeout
from cocotb.utils import get_sim_time
from pyuvm import ConfigDB, test, uvm_sequence
from testbench import (
    BaseScoreboard,
    BaseTest,
    MuBiFalse,
    MuBiTrue,
)

REPLICAS = ["a", "b", "c"]
NO_FAULT = [False] * len(REPLICAS)

# =============================================================================


class FaultScoreboard(BaseScoreboard):
    def build_phase(self):
        super().build_phase()

        # (replica, start, end) of every upset window [ps]
        self.upsets = []

        # Reset assertion times [ps]
        self.resets = []

    async def run_phase(self):
        while True:
            await FallingEdge(cocotb.top.rst_ni)
            self.resets.append(get_sim_time(units="ps"))

    def error(self, msg):
        self.logger.error(msg)
        self.passed = False

    def fault_at(self, t):
        i = bisect_right(self.fault_times, t) - 1
        return self.fault_states[i] if i >= 0 else NO_FAULT

    def next_reset(self, t):
        return bisect_left(self.resets, t)

    def reset_time(self, i):
        return self.resets[i] if i < len(self.resets) else math.inf

    def collect_faults(self):
        self.fault_times = []
        self.fault_states = []
        while self.fault_port.can_get():
            _, fault = self.fault_port.try_get()
            self.fault_times.append(fault.timestamp)
            self.fault_states.append(fault.fault)

    def collect_events(self):
        """
        Pairs AXI transactions by their order on each bus.
        A replica's order may diverge after its fault is flagged (e.g. a dropped
        rlast merges two reads); stays flagged until the reset and is not compared.
        """
        ports = {
            "a": self.a_m_axi_tr_port,
            "b": self.b_m_axi_tr_port,
            "c": self.c_m_axi_tr_port,
        }

        events = []
        while self.s_axi_tr_port.can_get():
            missing = [bus for bus, port in ports.items() if not port.can_get()]
            if missing:
                for bus in missing:
                    self.error(f"No more transactions observed on AXI {bus.upper()} port")
                break

            _, tr_s = self.s_axi_tr_port.try_get()
            event = {"s": tr_s}
            for bus, port in ports.items():
                _, event[bus] = port.try_get()

            if isinstance(tr_s, AxiWriteTransaction):
                timestamp = tr_s.b.timestamp
            elif isinstance(tr_s, AxiReadTransaction):
                timestamp = tr_s.r[-1].timestamp
            else:
                assert False, type(tr_s)

            # Faults are reported with 1-2 cycle delay
            events.append((timestamp + self.fault_delay, event))

        return events

    def check_transactions(self, events):
        """
        Compares S with the replica selected by the fault state
        """
        for timestamp, event in events:
            fault = self.fault_at(timestamp)

            # A replica differing from S shows an upset had an effect on it
            for bus in REPLICAS:
                if event[bus] != event["s"]:
                    self.effective_upsets[bus].add(self.next_reset(timestamp))

            # Get a correct AXI transaction basing of the current indicated
            # fault state
            if fault == [False, False, False]:
                m_axi = event["a"]
            elif fault == [True, False, False]:
                m_axi = event["b"]
            elif fault == [False, True, False]:
                m_axi = event["c"]
            elif fault == [False, False, True]:
                m_axi = event["a"]
            else:
                # TODO: Handle the case, currently should not happen in this
                # test
                assert False, fault

            # Compare
            if event["s"] != m_axi:
                self.error(f"AXI transaction mismatch at {timestamp}ps")
                self.error(f" Fault: {str(fault)}")
                for ev in REPLICAS + ["s"]:
                    self.error(f" AXI {ev.upper()}:")
                    for line in str(event[ev]).splitlines():
                        self.error("  " + line)

    def check_anomalies(self):
        while self.anomaly_ports["s"].can_get():
            _, anomaly = self.anomaly_ports["s"].try_get()
            self.error(f"Anomaly on AXI S: {str(anomaly)}")

        for i, bus in enumerate(REPLICAS):
            port = self.anomaly_ports[bus]
            while port.can_get():
                _, anomaly = port.try_get()
                reset_num = self.next_reset(anomaly.timestamp)
                self.effective_upsets[bus].add(reset_num)

                end = self.reset_time(reset_num)
                if not self.fault_at(end)[i]:
                    self.error(f"Anomaly on AXI {bus.upper()}, not flagged by {end}ps: {anomaly}")

    def check_fault_causes(self):
        prev = NO_FAULT
        for timestamp, fault in zip(self.fault_times, self.fault_states):
            for i, bus in enumerate(REPLICAS):
                if not fault[i] or prev[i]:
                    continue

                # Upset window, extended by the fault delay and a cycle of margin
                upset = any(
                    b == bus and start <= timestamp <= end + self.fault_delay + self.period
                    for b, start, end in self.upsets
                )
                if not upset:
                    self.error(
                        f"Fault on AXI {bus.upper()} raised at {timestamp}ps without an upset"
                    )
                elif self.next_reset(timestamp) not in self.effective_upsets[bus]:
                    self.error(
                        f"Fault on AXI {bus.upper()} raised at {timestamp}ps, "
                        "but the upset had no observable effect"
                    )
            prev = fault

    def check_phase(self):
        self.period = ConfigDB().get(None, "", "TEST_CLK_PERIOD") * 1000  # [ps]
        # A fault is flagged up to 2 cycles after the bus beat causing it
        self.fault_delay = 2 * self.period
        self.passed = True

        # Replica -> indices of the next reset for upsets on it with an observable effect
        self.effective_upsets = {bus: set() for bus in REPLICAS}

        self.collect_faults()
        events = self.collect_events()
        if not events:
            self.error("No AXI transactions observed")
            return

        self.check_transactions(events)
        self.check_anomalies()
        self.check_fault_causes()


# =============================================================================


class TransactionSequenceWithFaultInjection(uvm_sequence):
    """
    This sequence stores pairs of transaction items and signal upsets. Prior
    to executing a transaction item, upsets are imposed on the communication bus
    and cleared once the transaction is complete. Upset windows are recorded
    in upsets as (replica, start, end) [ps].
    """

    class Item:
        def __init__(self, tr=None, upsets=None):
            self.tr = tr
            # (replica, bus bundle, signal, value)
            self.upsets = [] if upsets is None else upsets

    def __init__(self, name, items, seqr, upsets):
        self.items = items
        self.seqr = seqr
        self.upsets = upsets
        self.logger = seqr.logger
        super().__init__(name)

    async def body(self):
        for item in self.items:

            # Set bus upsets
            start = get_sim_time(units="ps")
            for _, bus, sig, val in item.upsets:
                bus.upsets[sig] = val

            await self.seqr.start_item(item.tr)
            await self.seqr.finish_item(item.tr)

            # Clear bus upsets
            end = get_sim_time(units="ps")
            for replica in {replica for replica, *_ in item.upsets}:
                self.upsets.append((replica, start, end))

            for bus in {bus for _, bus, _, _ in item.upsets}:
                bus.upsets = dict()
                bus.upset()


# =============================================================================


def transaction(type, address, id, length=None, data=None):
    tr = AxiTransaction()
    tr.type = type
    tr.address = address
    tr.id = id
    tr.length = length
    tr.data = data
    return tr


def random_transaction(written):
    type = random.choice(list(AxiTransactionType))
    address = random.randrange(1 << 32)
    id = random.randrange(1 << 4)

    if type == AxiTransactionType.WRITE:
        data = bytearray(random.randrange(256) for _ in range(8))
        written.append(address)
        return transaction(type, address, id, data=data)

    if written and random.random() < 0.75:
        address = (random.choice(written) + random.randrange(8)) % (1 << 32)
    return transaction(type, address, id, length=random.randint(1, 16))


class BaseFaultTest(BaseTest):
    def __init__(self, name, parent):
        super().__init__(name, parent, FaultScoreboard)

    def response_bus(self, replica, tr):
        bus_obj = getattr(self.env, "m_axi_" + replica)
        if tr.type == AxiTransactionType.WRITE:
            return bus_obj.write.b
        elif tr.type == AxiTransactionType.READ:
            return bus_obj.read.r
        else:
            assert False, tr.type

    async def run_sequence(self, items):
        period = ConfigDB().get(None, "", "TEST_CLK_PERIOD")  # [ns]
        sequencer = ConfigDB().get(None, "", "M_AXI_AGENT").sequencer
        sequence = TransactionSequenceWithFaultInjection(
            "seq", items, sequencer, self.env.scoreboard.upsets
        )

        # Allow 20 cycles per transaction plus 50; a transaction takes a few
        timeout = (20 * len(items) + 50) * period
        await with_timeout(sequence.start(), timeout, "ns")


@test()
class TestFaults(BaseFaultTest):
    async def run(self):
        iterations = ConfigDB().get(None, "", "TEST_ITERATIONS")

        # Addresses written so far; Contents kept across resets
        written = []

        for it in range(iterations):
            # Generate items
            items = [
                TransactionSequenceWithFaultInjection.Item(random_transaction(written))
                for _ in range(20)
            ]

            # Upset
            if random.random() < 0.50:
                which = random.randrange(len(items))
                replica = random.choice(REPLICAS)
                bus_obj = self.response_bus(replica, items[which].tr)

                # Discover bus signals
                # Don't upset valid/ready not to break handshake
                # Don't upset rid/bid not to confuse bus monitor
                signals = [
                    s
                    for s in dir(bus_obj)
                    if isinstance(getattr(bus_obj, s), ModifiableObject)
                    and "valid" not in s
                    and "ready" not in s
                    and "id" not in s
                ]

                # Upset
                signal = random.choice(signals)
                value = random.randrange(1 << len(getattr(bus_obj, signal)))
                items[which].upsets.append((replica, bus_obj, signal, value))

            await self.run_sequence(items)
            await self.reset()


@test()
class TestRlastFaults(BaseFaultTest):
    def assert_flagged(self, replica, context):
        """
        Asserts that only the given replica is flagged as faulted (none if
        replica is None)
        """
        for other in REPLICAS:
            sig = getattr(cocotb.top, f"{other}_m_axi_fault_o")
            expected = MuBiTrue if other == replica else MuBiFalse
            assert (
                sig.value == expected
            ), f"{context}: {other}_m_axi_fault_o={sig.value}, expected {expected}"

    async def run(self):
        Item = TransactionSequenceWithFaultInjection.Item

        def read(address, length, id):
            return transaction(AxiTransactionType.READ, address, id, length=length)

        def write(address, data, id):
            return transaction(AxiTransactionType.WRITE, address, id, data=data)

        written = []
        for replica in REPLICAS:
            for value, what in [(0, "dropped"), (1, "early")]:
                self.logger.info(f"rlast {what} on AXI {replica.upper()}")

                base = random.randrange(1 << 28) * 8
                data = bytearray(random.randrange(256) for _ in range(24))
                written.append(base)

                # Known data, then a 3-beat read with rlast upset, followed
                # by reads with the same ID
                target_id = 5
                target = read(base, 24, target_id)
                items = [
                    Item(write(base, data, target_id)),  # Populate memory
                    # Read seq with rlast upset
                    Item(target, [(replica, self.response_bus(replica, target), "rlast", value)]),
                    # Same ID (upset leads to the transactions being merged)
                    Item(read(base + 8, 16, target_id)),
                    Item(read(base, 8, target_id)),
                    Item(read(base, 8, 3)),
                ]

                await self.run_sequence(items)
                await ClockCycles(cocotb.top.clk_i, 2)

                # Only the 'replica' is flagged
                self.assert_flagged(replica, f"rlast {what} on AXI {replica.upper()}")

                await self.reset()

                # Clean traffic after reset
                await self.run_sequence([Item(random_transaction(written)) for _ in range(10)])
                await ClockCycles(cocotb.top.clk_i, 2)
                self.assert_flagged(None, f"after rlast {what} on AXI {replica.upper()}")
                await self.reset()

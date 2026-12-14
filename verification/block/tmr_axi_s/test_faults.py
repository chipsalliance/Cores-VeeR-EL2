# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Antmicro <www.antmicro.com>

import math
import random
from bisect import bisect_left, bisect_right
from copy import deepcopy

import cocotb
from axi_agent import (
    AxiReadTransaction,
    AxiTransaction,
    AxiTransactionType,
    AxiWriteTransaction,
)
from cocotb.handle import Force, ModifiableObject, Release
from cocotb.triggers import Combine, FallingEdge, RisingEdge, Timer
from cocotb.utils import get_sim_time
from cocotbext.axi import AxiBurstType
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


@test(timeout_time=50000, timeout_unit="ns")
class TestFaults(BaseTest):
    def __init__(self, name, parent):
        super().__init__(name, parent, FaultScoreboard)

    async def run(self):
        iterations = ConfigDB().get(None, "", "TEST_ITERATIONS")

        for it in range(iterations):

            # Generate items
            items = []
            for i in range(20):

                # Transaction
                tr = AxiTransaction()
                tr.type = random.choice(list(AxiTransactionType))
                tr.address = random.randrange(1 << 32)
                tr.id = random.randrange(1 << 4)

                if tr.type == AxiTransactionType.WRITE:
                    tr.data = bytearray([random.randrange(256) for j in range(8)])

                elif tr.type == AxiTransactionType.READ:
                    # Up to 16 bytes, so some reads span two beats
                    tr.length = random.randint(1, 16)

                else:
                    assert False, tr.type

                item = TransactionSequenceWithFaultInjection.Item(tr)
                items.append(item)

            # Upset
            if random.random() < 0.50:
                which = random.randrange(len(items))
                replica = random.choice(REPLICAS)
                bus_obj = getattr(self.env, "m_axi_" + replica)
                tr = items[which].tr

                # Get bus bundle basing on transaction direction
                if tr.type == AxiTransactionType.WRITE:
                    bus_obj = bus_obj.write.b
                elif tr.type == AxiTransactionType.READ:
                    bus_obj = bus_obj.read.r
                else:
                    assert False, tr.type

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

            # Get sequencer
            sequencer = ConfigDB().get(None, "", "M_AXI_AGENT").sequencer
            # Create sequence
            sequence = TransactionSequenceWithFaultInjection(
                "seq", items, sequencer, self.env.scoreboard.upsets
            )

            # Run the sequence
            await sequence.start()

            # Reset
            await self.reset()

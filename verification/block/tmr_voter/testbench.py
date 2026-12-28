# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Antmicro <www.antmicro.com>

import os

from cocotb.binary import BinaryValue
from cocotb.clock import Clock
from cocotb.triggers import ClockCycles, FallingEdge, RisingEdge
from pyuvm import *

# ==============================================================================

# FIXME: Sync with makefile somehow
MuBiFalse = 0b01
MuBiTrue = 0b10


def mubi_from_bool(b):
    return MuBiTrue if b else MuBiFalse


# ==============================================================================


def predict_dut(in_a, in_b, in_c, en_a, en_b, en_c):

    # Disabled inputs are substituted with the next one
    en = [en_a == MuBiTrue, en_b == MuBiTrue, en_c == MuBiTrue]
    in_a, in_b, in_c = (
        in_a if en[0] else in_b,
        in_b if en[1] else in_c,
        in_c if en[2] else in_a,
    )

    # Majority voting
    pred_out = (in_a & in_b) | (in_a & in_c) | (in_b & in_c)

    # Faults
    pred_fault_a = (in_a != pred_out) and en[0]
    pred_fault_b = (in_b != pred_out) and en[1]
    pred_fault_c = (in_c != pred_out) and en[2]

    # Critical. With fewer than 3 inputs enabled any fault is critical
    pred_faults = sum([pred_fault_a, pred_fault_b, pred_fault_c])
    pred_fault_maj = pred_faults >= 2
    pred_crit = pred_faults >= 2 or (pred_faults > 0 and not all(en))

    # Map to MuBi, return
    return (
        pred_out,
        mubi_from_bool(pred_fault_a or pred_fault_maj),
        mubi_from_bool(pred_fault_b or pred_fault_maj),
        mubi_from_bool(pred_fault_c or pred_fault_maj),
        mubi_from_bool(pred_crit),
    )


# ==============================================================================


class DriverItem(uvm_sequence_item):
    def __init__(self, signals=None):
        super().__init__("DriverItem")
        self.signals = dict() if signals is None else signals

    def __str__(self):
        return str(self.signals)


class BusDriver(uvm_driver):

    def __init__(self, *args, **kwargs):
        self.uut = kwargs["uut"]
        del kwargs["uut"]
        super().__init__(*args, **kwargs)

    async def run_phase(self):
        clock = self.uut.clk_i

        while True:
            it = await self.seq_item_port.get_next_item()

            await RisingEdge(clock)
            for k, v in it.signals.items():
                assert hasattr(self.uut, k), k
                s = getattr(self.uut, k)
                s.value = v

            self.seq_item_port.item_done()


# ==============================================================================


class MonitorItem(uvm_sequence_item):
    def __init__(self, signals):
        super().__init__("MonitorItem")
        self.signals = signals

    def __str__(self):
        return str(self.signals)


class BusMonitor(uvm_component):

    def __init__(self, *args, **kwargs):
        self.uut = kwargs["uut"]
        self.signals = kwargs["signals"]

        del kwargs["uut"]
        del kwargs["signals"]

        super().__init__(*args, **kwargs)

    def build_phase(self):
        self.ap = uvm_analysis_port("ap", self)

    async def run_phase(self):
        clock = self.uut.clk_i

        while True:
            await RisingEdge(clock)

            signals = dict()
            for k in self.signals:
                assert hasattr(self.uut, k), k
                s = getattr(self.uut, k)
                signals[k] = s.value

            self.ap.write(MonitorItem(signals))


# ==============================================================================


class BaseScoreboard(uvm_component):

    def build_phase(self):
        self.passed = False
        self.fifo = uvm_tlm_analysis_fifo("fifo", self)
        self.port = uvm_get_port("port", self)

    def connect_phase(self):
        self.port.connect(self.fifo.get_export)

    def check_phase(self):
        self.passed = True

        while self.port.can_get():
            _, it = self.port.try_get()
            self.logger.debug(str(it))

            in_a = it.signals["in_a"]
            in_b = it.signals["in_b"]
            in_c = it.signals["in_c"]

            en_a = it.signals["en_a"]
            en_b = it.signals["en_b"]
            en_c = it.signals["en_c"]

            # Predict
            pred_out, pred_fault_a, pred_fault_b, pred_fault_c, pred_crit = predict_dut(
                in_a, in_b, in_c, en_a, en_b, en_c
            )

            # Check MuBi
            assert it.signals["fault_a"] in [MuBiTrue, MuBiFalse]
            assert it.signals["fault_b"] in [MuBiTrue, MuBiFalse]
            assert it.signals["fault_c"] in [MuBiTrue, MuBiFalse]
            assert it.signals["critical"] in [MuBiTrue, MuBiFalse]

            # Check
            if pred_out is not None:
                assert pred_out == it.signals["out"]

            assert pred_fault_a == it.signals["fault_a"]
            assert pred_fault_b == it.signals["fault_b"]
            assert pred_fault_c == it.signals["fault_c"]
            assert pred_crit == it.signals["critical"]

    def final_phase(self):
        if not self.passed:
            self.logger.critical("{} reports a failure".format(type(self)))
            assert False


# ==============================================================================


class BaseEnv(uvm_env):
    """
    Base PyUVM test environment
    """

    def __init__(self, name, parent, scb_class):
        super().__init__(name, parent)
        self.scb_class = scb_class

    def build_phase(self):

        ConfigDB().set(None, "*", "TEST_CLK_PERIOD", 1)
        ConfigDB().set(None, "*", "TEST_ITERATIONS", 100)

        # Sequencers
        self.bus_seqr = uvm_sequencer("bus_seqr", self)
        # Driver
        self.bus_drv = BusDriver("bus_drv", self, uut=cocotb.top)
        # Monitors
        self.bus_mon = BusMonitor(
            "bus_mon",
            self,
            uut=cocotb.top,
            signals=[
                "in_a",
                "in_b",
                "in_c",
                "en_a",
                "en_b",
                "en_c",
                "out",
                "fault_a",
                "fault_b",
                "fault_c",
                "critical",
            ],
        )

        # Scoreboard(s)
        self.scoreboard = None
        if self.scb_class is not None:
            self.scoreboard = self.scb_class("scoreboard", self)

        ConfigDB().set(None, "*", "SEQR", self.bus_seqr)

    def connect_phase(self):
        self.bus_drv.seq_item_port.connect(self.bus_seqr.seq_item_export)
        if self.scoreboard:
            self.bus_mon.ap.connect(self.scoreboard.fifo.analysis_export)


# ==============================================================================


class BaseTest(uvm_test):
    """
    Base PyUVM test for the module
    """

    def __init__(self, name, parent, seq_class, scb_class=None):
        super().__init__(name, parent)
        self.seq_class = seq_class
        self.scb_class = scb_class

        # Synchronize pyuvm logging level with cocotb logging level. Unclear
        # why it does not happen automatically.
        level = logging.getLevelName(os.environ.get("COCOTB_LOG_LEVEL", "INFO"))
        uvm_report_object.set_default_logging_level(level)

    def build_phase(self):
        self.env = BaseEnv("env", self, self.scb_class)

    def end_of_elaboration_phase(self):
        super().end_of_elaboration_phase()
        self.seq = self.seq_class.create("stimulus")

    def start_clock(self, name):
        period = ConfigDB().get(None, "", "TEST_CLK_PERIOD")
        sig = getattr(cocotb.top, name)
        clock = Clock(sig, period, units="ns")
        cocotb.start_soon(clock.start(start_high=False))

    async def run_phase(self):
        self.raise_objection()

        # Initialize signals
        cocotb.top.in_a.value = 0
        cocotb.top.in_b.value = 0
        cocotb.top.in_c.value = 0

        cocotb.top.en_a.value = MuBiFalse
        cocotb.top.en_b.value = MuBiFalse
        cocotb.top.en_c.value = MuBiFalse

        # Start clock
        self.start_clock("clk_i")
        await ClockCycles(cocotb.top.clk_i, 2)

        # Run the sequece
        await self.seq.start()
        await ClockCycles(cocotb.top.clk_i, 2)
        self.drop_objection()

    async def run(self):
        raise NotImplementedError()

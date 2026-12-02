#
# Copyright (c) 2026 Antmicro
# SPDX-License-Identifier: Apache-2.0

import os

import if_common
from cocotb.utils import get_sim_time
from if_common import (
    BusDriver,
    BusItem,
    BusMonitor,
    FaultItem,
    FaultMonitor,
    MuBiFalse,
    MuBiTrue,
)
from pyuvm import *

# ==============================================================================


class BaseScoreboard(uvm_component):
    """
    Base PyUVM scoreboard
    """

    def build_phase(self):
        self.passed = False

        self.veer_bus_fifo = uvm_tlm_analysis_fifo("veer_bus_fifo", self)
        self.veer_bus_port = uvm_get_port("veer_bus_port", self)

        self.out_bus_fifo = uvm_tlm_analysis_fifo("out_bus_fifo", self)
        self.out_bus_port = uvm_get_port("out_bus_port", self)

        self.fault_fifo = uvm_tlm_analysis_fifo("fault_fifo", self)
        self.fault_port = uvm_get_port("fault_port", self)

    def connect_phase(self):
        self.veer_bus_port.connect(self.veer_bus_fifo.get_export)
        self.out_bus_port.connect(self.out_bus_fifo.get_export)
        self.fault_port.connect(self.fault_fifo.get_export)

    def check_phase(self):
        raise NotImplementedError()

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
        self.clock_domain = parent.clock_domain

    def build_phase(self):

        bus_signals = [
            "dccm_ecc_single_error",
            "dccm_ecc_double_error",
            "dccm_clken",
            "dccm_wren_bank",
            "dccm_addr_bank",
            "dccm_wr_data_bank",
            "dccm_wr_ecc_bank",
            "dccm_bank_dout",
            "dccm_bank_ecc",
        ]

        ConfigDB().set(None, "*", "TEST_CLK_PERIOD", 1)
        ConfigDB().set(None, "*", "TEST_ITERATIONS", 100)

        # VeeR-side bus request driver
        self.veer_bus_driver = BusDriver("veer_bus_driver", self, clock_domain=self.clock_domain)

        # VeeR-side bus sequencer
        self.veer_bus_seqr = uvm_sequencer("veer_bus_seqr", self)

        # VeeR-side bus monitor
        self.veer_bus_monitor = BusMonitor(
            "veer_bus_monitor",
            self,
            clock_domain=self.clock_domain,
            signals=[s + "_veer" for s in bus_signals],
        )

        # TMR-side bus request driver
        self.tmr_bus_driver = BusDriver("tmr_bus_driver", self, clock_domain=self.clock_domain)

        # TMR-side bus sequencer
        self.tmr_bus_seqr = uvm_sequencer("tmr_bus_seqr", self)

        # TMR complex output side bus monitor
        self.out_bus_monitor = BusMonitor(
            "out_bus_monitor",
            self,
            clock_domain=self.clock_domain,
            signals=bus_signals,
        )

        # Fault status output monitor
        self.fault_monitor = FaultMonitor(
            "fault_monitor",
            self,
            clock_domain=self.clock_domain,
            signals=[
                cocotb.top.dccm_fault_q[0],
                cocotb.top.dccm_fault_q[1],
                cocotb.top.dccm_fault_q[2],
            ],
        )

        # Scoreboard(s)
        self.scoreboard = None
        if self.scb_class is not None:
            self.scoreboard = self.scb_class("scoreboard", self)

    def connect_phase(self):
        self.veer_bus_driver.seq_item_port.connect(self.veer_bus_seqr.seq_item_export)
        self.tmr_bus_driver.seq_item_port.connect(self.tmr_bus_seqr.seq_item_export)
        if self.scoreboard:
            self.veer_bus_monitor.ap.connect(self.scoreboard.veer_bus_fifo.analysis_export)
            self.out_bus_monitor.ap.connect(self.scoreboard.out_bus_fifo.analysis_export)
            self.fault_monitor.ap.connect(self.scoreboard.fault_fifo.analysis_export)


# ==============================================================================


class BaseTest(if_common.BaseTest):
    """
    Base PyUVM test for the module
    """

    def __init__(self, name, parent, scb_class=None):
        super().__init__(
            name,
            parent,
            clk_name="clk",
            rst_name="rst_l",
            scb_class=scb_class,
            env_class=BaseEnv,
        )

    async def initial(self):

        # Initialize
        cocotb.top.dccm_output_inhibit.value = MuBiFalse

        cocotb.top.dccm_fault_clr[0].value = MuBiFalse
        cocotb.top.dccm_fault_clr[1].value = MuBiFalse
        cocotb.top.dccm_fault_clr[2].value = MuBiFalse

        cocotb.top.dccm_fault_d[0].value = MuBiFalse
        cocotb.top.dccm_fault_d[1].value = MuBiFalse
        cocotb.top.dccm_fault_d[2].value = MuBiFalse

        cocotb.top.core_active[0].value = MuBiTrue
        cocotb.top.core_active[1].value = MuBiTrue
        cocotb.top.core_active[2].value = MuBiTrue

        cocotb.top.dccm_ecc_single_error_veer.value = [0] * 3
        cocotb.top.dccm_ecc_double_error_veer.value = [0] * 3
        cocotb.top.dccm_clken_veer.value = [0] * 3
        cocotb.top.dccm_wren_bank_veer.value = [0] * 3
        cocotb.top.dccm_addr_bank_veer.value = [0] * 3
        cocotb.top.dccm_wr_data_bank_veer.value = [0] * 3
        cocotb.top.dccm_wr_ecc_bank_veer.value = [0] * 3
        cocotb.top.dccm_bank_dout.value = 0
        cocotb.top.dccm_bank_ecc.value = 0

        cocotb.top.dccm_ecc_single_error_veer.value = [0] * 3
        cocotb.top.dccm_ecc_double_error_veer.value = [0] * 3
        cocotb.top.dccm_write_readback_error_veer.value = [0] * 3

# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Antmicro <www.antmicro.com>

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import ClockCycles, ReadWrite
from pyuvm import test
from testbench import BaseTest, MuBiFalse, MuBiTrue

# =============================================================================


@test()
class TestDclsRecoveryIdle(BaseTest):
    """
    With only 2 cores active a disagreement between them is fatal and the
    recovery FSM stays idle
    """

    def __init__(self, name, parent):
        super().__init__(name, parent)

    async def run(self):
        clk = cocotb.top.clk
        cocotb.start_soon(Clock(clk, 10, "ns").start())

        cocotb.top.core_active_2.value = MuBiFalse
        cocotb.top.rst_l.value = 0
        await ClockCycles(clk, 5)
        cocotb.top.rst_l.value = 1
        await ClockCycles(clk, 20)
        assert cocotb.top.tmr_fatal.value == MuBiFalse

        # Make core 0 alone start an LSU write
        cocotb.top.force_core_id.value = 0
        cocotb.top.force_address_select.value = 17
        cocotb.top.force_release.value = 1
        cocotb.top.force_data.value = 1
        cocotb.top.force_update.value = 1
        await ReadWrite()
        cocotb.top.force_update.value = 0

        for _ in range(100):
            await ClockCycles(clk, 1)
            assert cocotb.top.tmr_recovery_pending.value != MuBiTrue, "Recovery started"
        assert cocotb.top.tmr_fatal.value == MuBiTrue, "No fatal error"

        # The output checks of the environment do not apply to disagreeing cores
        while self.env.scoreboard.port.can_get():
            self.env.scoreboard.port.try_get()

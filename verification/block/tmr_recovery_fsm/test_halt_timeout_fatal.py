# Copyright (c) 2026 Antmicro <www.antmicro.com>
# SPDX-License-Identifier: Apache-2.0
"""Recovery halt timeout with action = fatal error (tmr_halt_timeout_action = 0)"""

from cocotb.triggers import ReadOnly, RisingEdge
from halt_timeout_common import (
    ACTION_RESET,
    MIN_ACKABLE_TIMEOUT,
    TIMEOUT,
    HaltTimeoutBase,
    HaltTimeoutNotExpiredBase,
)
from pyuvm import test
from testbench import BaseTest, MuBiTrue

CONFIGURED = TIMEOUT != 0 and not ACTION_RESET


@test(skip=not CONFIGURED)
class TestHaltTimeoutFatal(HaltTimeoutBase):
    """fatal_err is raised after the timeout and recovery stops"""

    def __init__(self, name, parent):
        BaseTest.__init__(self, name, parent, None)

    async def run(self):
        dut = self.dut()
        for _ in range(self.iterations()):
            faulty, stalled = self.pick_cores()
            await self.start_recovery(faulty, stalled)

            cycles = 0
            while True:
                await RisingEdge(dut.clk)
                await ReadOnly()
                if dut.fatal_err.value == MuBiTrue:
                    break
                assert dut.sync_rst_l.value == 1, "Unexpected core reset"
                assert dut.recovery_gpr_en_veer[0].value != MuBiTrue, "Recovery not halted"
                cycles += 1
                assert cycles <= TIMEOUT, f"No fatal after {cycles} cycles (timeout {TIMEOUT})"
            # start_recovery() returns 1 cycle after entering HALT_CORES and the
            # first check above is one cycle later
            assert cycles == max(
                TIMEOUT - 2, 0
            ), f"Fatal after {cycles + 2} cycles, expected {TIMEOUT}"

            # A late acknowledge must not resume the recovery
            await RisingEdge(dut.clk)
            for i in stalled:
                dut.mpc_debug_halt_ack_veer[i].value = 1
            for _ in range(32):
                await RisingEdge(dut.clk)
                await ReadOnly()
                assert dut.fatal_err.value == MuBiTrue, "fatal_err deasserted"
                assert dut.mpc_debug_halt_req_veer[0].value == 1, "FSM left HALT_CORES"
                assert dut.recovery_gpr_en_veer[0].value != MuBiTrue, "Recovery resumed"
                assert dut.sync_rst_l.value == 1, "Unexpected core reset"

            await self.finish()


@test(skip=not CONFIGURED or TIMEOUT < MIN_ACKABLE_TIMEOUT)
class TestHaltTimeoutFatalNotExpired(HaltTimeoutNotExpiredBase):
    """Acknowledge before the timeout: no fatal error, normal recovery"""

# Copyright (c) 2026 Antmicro <www.antmicro.com>
# SPDX-License-Identifier: Apache-2.0
"""Recovery halt timeout with action = reset without recovery (tmr_halt_timeout_action = 1)"""

import random

from cocotb.triggers import ReadOnly, RisingEdge
from halt_timeout_common import (
    ACTION_RESET,
    MIN_ACKABLE_TIMEOUT,
    TIMEOUT,
    HaltTimeoutBase,
    HaltTimeoutNotExpiredBase,
)
from pyuvm import test
from testbench import BaseTest, MuBiFalse, MuBiTrue

CONFIGURED = TIMEOUT != 0 and ACTION_RESET


@test(skip=not CONFIGURED)
class TestHaltTimeoutReset(HaltTimeoutBase):
    """Cores are reset and restarted from rst_vec without state restore"""

    def __init__(self, name, parent):
        BaseTest.__init__(self, name, parent, None)

    async def run(self):
        dut = self.dut()
        for _ in range(self.iterations()):
            rst_vec = random.randrange(0, 2**31)
            dut.rst_vec.value = rst_vec
            faulty, stalled = self.pick_cores()
            await self.start_recovery(faulty, stalled)

            saw_reset = False
            saw_run_req = False
            cycles = 0
            while True:
                await RisingEdge(dut.clk)
                await ReadOnly()
                cycles += 1
                assert cycles < TIMEOUT + 1000, "Recovery did not finish"

                assert dut.fatal_err.value != MuBiTrue, "Unexpected fatal error"
                for i in range(3):
                    assert dut.recovery_gpr_wen_veer[i].value == 0, "GPR restored on cold reset"
                    assert dut.recovery_csr_wen_veer[i].value == 0, "CSR restored on cold reset"
                    assert (
                        dut.recovery_pause_write_veer[i].value == 0
                    ), "MCPC restored on cold reset"

                if dut.sync_rst_l.value == 0:
                    if not saw_reset:
                        assert cycles + 1 >= TIMEOUT, f"Reset too early: {cycles + 1} < {TIMEOUT}"
                    saw_reset = True
                    for i in range(3):
                        assert dut.rst_vec_veer[i].value == rst_vec, "Reset vector is not rst_vec"

                if dut.mpc_debug_run_req_veer[0].value == 1 and not saw_run_req:
                    assert saw_reset, "Run requested before reset"
                    saw_run_req = True
                    for i in range(3):
                        assert dut.rst_vec_veer[i].value == rst_vec, "Reset vector is not rst_vec"
                    await RisingEdge(dut.clk)
                    for i in range(3):
                        dut.mpc_debug_halt_ack_veer[i].value = 0
                        dut.mpc_debug_run_ack_veer[i].value = 1
                    continue

                if dut.clear_external_flag.value == MuBiTrue:
                    await RisingEdge(dut.clk)
                    dut.external_flag.value = MuBiFalse
                    for i in range(3):
                        dut.faulty_core[i].value = MuBiFalse
                    continue

                if saw_run_req and dut.pending.value != MuBiTrue:
                    break

            # FSM is back in IDLE
            for _ in range(8):
                await RisingEdge(dut.clk)
                await ReadOnly()
                assert dut.pending.value != MuBiTrue
                assert dut.sync_rst_l.value == 1

            await self.finish()


@test(skip=not CONFIGURED or TIMEOUT < MIN_ACKABLE_TIMEOUT)
class TestHaltTimeoutResetNotExpired(HaltTimeoutNotExpiredBase):
    """Acknowledge before the timeout: no cold reset, normal recovery"""

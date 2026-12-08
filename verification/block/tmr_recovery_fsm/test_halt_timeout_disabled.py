# Copyright (c) 2026 Antmicro <www.antmicro.com>
# SPDX-License-Identifier: Apache-2.0
"""Recovery halt timeout disabled (tmr_halt_timeout_cycles = 0)"""

from cocotb.triggers import ReadOnly, RisingEdge
from halt_timeout_common import TIMEOUT, HaltTimeoutBase
from pyuvm import test
from testbench import MuBiTrue


@test(skip=TIMEOUT != 0)
class TestHaltTimeoutDisabled(HaltTimeoutBase):
    """The FSM waits for the acknowledge indefinitely"""

    async def run(self):
        dut = self.dut()
        for _ in range(self.iterations()):
            faulty, stalled = self.pick_cores()
            await self.start_recovery(faulty, stalled)
            for _ in range(2000):
                await RisingEdge(dut.clk)
                await ReadOnly()
                assert dut.fatal_err.value != MuBiTrue
                assert dut.sync_rst_l.value == 1
                assert dut.mpc_debug_halt_req_veer[0].value == 1

            # Acknowledge, the recovery must proceed to state retrieval
            await RisingEdge(dut.clk)
            for i in stalled:
                dut.mpc_debug_halt_ack_veer[i].value = 1
            for _ in range(8):
                await RisingEdge(dut.clk)
            await ReadOnly()
            assert dut.recovery_gpr_en_veer[0].value == MuBiTrue, "Recovery did not resume"
            await self.finish()

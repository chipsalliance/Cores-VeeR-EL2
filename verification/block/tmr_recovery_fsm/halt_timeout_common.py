# Copyright (c) 2026 Antmicro <www.antmicro.com>
# SPDX-License-Identifier: Apache-2.0
"""
Common code for the recovery halt timeout tests. The timeout is a build-time
configuration (veer.config tmr_halt_timeout_cycles / tmr_halt_timeout_action),
selected by the Makefile per test module and passed in through
HALT_TIMEOUT_CYCLES and HALT_TIMEOUT_ACTION.
"""

import os
import random

import cocotb
from cocotb.triggers import ClockCycles, ReadOnly, RisingEdge
from common_fsm import RegBusScoreboard
from pyuvm import ConfigDB
from testbench import BaseTest, MuBiFalse, MuBiTrue

TIMEOUT = int(os.environ.get("HALT_TIMEOUT_CYCLES", "0"))
ACTION_RESET = int(os.environ.get("HALT_TIMEOUT_ACTION", "0")) == 1

# The FSM leaves HALT_CORES once the combined acknowledge has been high for two
# consecutive cycles. Acknowledging in the first cycle in HALT_CORES, the
# counter reaches 2 before that, so shorter timeouts always expire.
MIN_ACKABLE_TIMEOUT = 3

# =============================================================================


class HaltTimeoutBase(BaseTest):
    """
    Drives the recovery FSM directly. A recovery is requested with a random set
    of cores flagged faulty, and a random non-empty subset of the remaining
    cores never acknowledges the halt request. This covers:
      - all 3 cores stalled, none flagged (common-mode stall),
      - 2 cores stalled, the acking core flagged (outvoted by the stalled pair),
      - 2 cores flagged, the remaining one stalled.
    """

    def __init__(self, name, parent):
        super().__init__(name, parent, RegBusScoreboard)

    def start_of_simulation_phase(self):
        self.logger.info(
            f"Halt timeout: {TIMEOUT} cycles, action: {'reset' if ACTION_RESET else 'fatal'}"
        )

    @staticmethod
    def dut():
        return cocotb.top

    @staticmethod
    def pick_cores():
        faulty = random.sample(range(3), random.randint(0, 2))
        unflagged = [i for i in range(3) if i not in faulty]
        stalled = random.sample(unflagged, random.randint(1, len(unflagged)))
        return faulty, stalled

    @staticmethod
    def iterations():
        return max(ConfigDB().get(None, "", "TEST_ITERATIONS"), 1)

    async def start_recovery(self, faulty, stalled):
        """
        Requests a recovery and returns 1 cycle after the FSM enters
        HALT_CORES, with every core except the stalled ones acknowledging.
        """
        dut = self.dut()
        for i in faulty:
            dut.faulty_core[i].value = MuBiTrue
        dut.external_flag.value = MuBiTrue

        cycles = 0
        while True:
            await RisingEdge(dut.clk)
            await ReadOnly()
            if dut.mpc_debug_halt_req_veer[0].value == 1:
                break
            cycles += 1
            assert cycles < 100, "Halt request not issued"

        await RisingEdge(dut.clk)
        for i in range(3):
            dut.mpc_debug_halt_ack_veer[i].value = int(i not in stalled)

    async def finish(self):
        dut = self.dut()
        await RisingEdge(dut.clk)
        dut.external_flag.value = MuBiFalse
        for i in range(3):
            dut.faulty_core[i].value = MuBiFalse
            dut.mpc_debug_halt_ack_veer[i].value = 0
            dut.mpc_debug_run_ack_veer[i].value = 0
        await self.reset()


class HaltTimeoutNotExpiredBase(HaltTimeoutBase):
    """Acknowledge arrives before the timeout: normal recovery, no action"""

    async def run(self):
        dut = self.dut()
        for _ in range(self.iterations()):
            faulty, stalled = self.pick_cores()
            await self.start_recovery(faulty, stalled)
            # Stalled cores acknowledge late, but early enough for the FSM to
            # see two consecutive cycles of acknowledge before the timeout
            await ClockCycles(dut.clk, random.randint(0, TIMEOUT - MIN_ACKABLE_TIMEOUT))
            for i in stalled:
                dut.mpc_debug_halt_ack_veer[i].value = 1
            retrieving = False
            for _ in range(TIMEOUT + 16):
                await RisingEdge(dut.clk)
                await ReadOnly()
                assert dut.fatal_err.value != MuBiTrue, "Timeout despite the acknowledge"
                if dut.recovery_gpr_en_veer[0].value == MuBiTrue:
                    retrieving = True
                if not retrieving:
                    assert dut.sync_rst_l.value == 1, "Cold reset despite the acknowledge"
            assert retrieving, "State retrieval not entered"
            await self.finish()

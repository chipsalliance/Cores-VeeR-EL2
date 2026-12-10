# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Antmicro <www.antmicro.com>

import cocotb
from cocotb.triggers import ReadWrite, Timer
from pyuvm import ConfigDB, test, uvm_sequence
from testbench import (
    BaseTest,
    DriverItem,
    MuBiFalse,
    MuBiTrue,
)

# =============================================================================


class Sequence(uvm_sequence):
    """
    Loop over all output signals leaving the inhibit to the DUT
    """

    def __init__(self, name, seqr):
        self.seqr = seqr
        super().__init__(name)

    async def body(self):
        env = ConfigDB().get(None, "", "env")

        for src_signals, dst_signals in env.signals:
            item = DriverItem()
            item.inhibit = None
            item.signals = src_signals
            await self.seqr.start_item(item)
            await self.seqr.finish_item(item)


@test()
class TestFatal(BaseTest):
    """
    Checks that outputs of the TMR complex stay inhibited after a fatal fault
    """

    def __init__(self, name, parent):
        super().__init__(name, parent)

    def end_of_elaboration_phase(self):
        super().end_of_elaboration_phase()
        self.seq = Sequence("seq", self.env.seqr)

    async def clock(self, cycles):
        for i in range(cycles):
            cocotb.top.clk.value = 1
            await Timer(5, "ns")
            cocotb.top.clk.value = 0
            await Timer(5, "ns")

    async def force_fatal(self, release, value=MuBiTrue):
        cocotb.top.force_core_id.value = 3
        cocotb.top.force_address_select.value = 1
        cocotb.top.force_release.value = release
        cocotb.top.force_data.value = value
        cocotb.top.force_update.value = 1
        await ReadWrite()
        cocotb.top.force_update.value = 0
        await ReadWrite()

    async def run(self):
        complex = cocotb.top.el2_tmr_complex
        assert complex.tmr_fatal.value == MuBiFalse
        assert complex.axi_output_inhibit.value == MuBiFalse

        # Pulse the fatal fault detection and let it latch
        await self.force_fatal(1)
        await self.clock(2)
        await self.force_fatal(0)
        await self.clock(2)

        assert complex.tmr_fatal.value == MuBiTrue
        assert complex.axi_output_inhibit.value == MuBiTrue

        # All outputs stay inhibited
        await self.seq.start()
        assert complex.axi_output_inhibit.value == MuBiTrue

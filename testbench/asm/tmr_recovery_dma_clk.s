// SPDX-License-Identifier: Apache-2.0

// TMR recoveries after 16 faults while the testbench accesses the DCCM and the ICCM through the DMA port
// (+enable_dma_inj, on by default in tools/tmr.mk). +dma_bus_clk_ratio=<n> slows down the DMA bus.

#include "common.s"

main:
    li x3, STDOUT
    li x5, 0x1b0                // command of tb_top_tmr.sv: report core 0 as faulty
    li x7, 0                    // number of faults
    li x8, 16
fault:
    sw x5, 0(x3)
    addi x7, x7, 1
wait:
    lw x6, 0x100(x3)            // number of finished recoveries
    bne x6, x7, wait
    bne x7, x8, fault
    j _finish

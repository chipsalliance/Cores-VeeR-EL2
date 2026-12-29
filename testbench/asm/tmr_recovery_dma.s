// SPDX-License-Identifier: Apache-2.0

// TMR recoveries while the DMA port is in use. Each turn has two of them:
// - A requested recovery while the testbench accesses the DCCM and the ICCM through the DMA port
//   (+enable_dma_inj, on by default in tools/tmr.mk).
// - A recovery after a fault. A few instructions after the fault, the program stores a word into
//   the ICCM. This store leaves through the LSU bus and comes back through the DMA port.

#include "common.s"

#define CMD_REQUEST        0xb2     // commands of tb_top_tmr.sv: request a recovery,
#define CMD_UPSET_X17      0x11b4   // overwrite x17 of core 0
#define RECOVERIES         0x100    // offset of the number of finished recoveries

main:
    li x3, STDOUT
    li x4, RV_ICCM_SADR + 0x1000
    li x9, RV_DCCM_SADR
    li x17, 0

.irp distance, 0, 1, 2, 3, 4, 5, 6, 7
    lw x6, RECOVERIES(x3)
    li x5, CMD_REQUEST
    sw x5, 0(x3)
1:  lw x7, RECOVERIES(x3)
    beq x7, x6, 1b

    li x5, CMD_UPSET_X17
.balign 64                          // one cache line: no fetch between the two stores
    sw x5, 0(x3)
    lw x6, RECOVERIES(x3)
    addi x8, x6, \distance          // waits for the load, x17 is overwritten by then
    sw x17, 0(x9)                   // DCCM: the vote sees the fault
.rept \distance
    nop
.endr
    sw x8, 0(x4)                    // ICCM
1:  lw x7, RECOVERIES(x3)
    beq x7, x6, 1b
    lw x7, 0(x4)
    bne x7, x8, fail
.endr
    j _finish

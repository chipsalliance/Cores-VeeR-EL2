// SPDX-License-Identifier: Apache-2.0

// Stores a row of words to the ICCM through the DMA port and loads the last word back after a fence.
// Each copy of the routine has one more instruction between the stores and the fence.
// The copies run from the ICCM, so their fetches keep the DMA FIFO full.

#include "common.s"

#define STORES 12
#define COPIES 16
#define COPY_SIZE 256

main:
    li x10, RV_ICCM_SADR        // move the copies to the ICCM
    la x11, copies
    la x12, copies_end
move:
    lw x13, 0(x11)
    sw x13, 0(x10)
    addi x11, x11, 4
    addi x10, x10, 4
    bltu x11, x12, move
    fence.i

    li x10, RV_ICCM_SADR
    li x11, RV_ICCM_SADR + COPIES*COPY_SIZE
    li x12, 0
    li x13, COPIES
next:
    addi x12, x12, 1            // value that this copy stores
    jalr x1, 0(x10)
    bne x14, x12, fail
    addi x10, x10, COPY_SIZE
    bne x12, x13, next
    j _finish

.altmacro
.macro copy gap
    .balign COPY_SIZE
    .set i, 0
    .rept STORES
    sw x12, 4*i(x11)
    .set i, i+1
    .endr
    .rept \gap
    nop
    .endr
    fence
    lw x14, 4*(STORES-1)(x11)
    .rept 32
    nop
    .endr
    ret
.endm

    .option norvc
    .balign COPY_SIZE
copies:
    .set n, 0
    .rept COPIES
    copy %n
    .set n, n+1
    .endr
    .balign COPY_SIZE
copies_end:

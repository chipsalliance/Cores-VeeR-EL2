// SPDX-License-Identifier: Apache-2.0
// Check the reset value and writable fields of Feature Disable Control.

#include "defines.h"

#define MFDC 0x7f9

#ifdef RV_BUILD_AXI4
#define MFDC_RESET 0x00070040
#else
#define MFDC_RESET 0x00070000
#endif

#ifdef RV_DCCM_WR_READBACK
#define MFDC_WRITABLE 0x000719cd
#else
#define MFDC_WRITABLE 0x0007194d
#endif

// Accumulate mismatches so the trace includes every test pattern.
.macro check_write value
    fence.i
    csrw MFDC, \value
    fence.i
    csrr t1, MFDC
    and t2, \value, s1
    xor t2, t2, t1
    or s2, s2, t2
.endm

.section .text
.global _start
_start:
    la t0, trap
    csrw mtvec, t0
    csrr s0, MFDC
    li t0, MFDC_RESET
    xor s2, s0, t0
    li s1, MFDC_WRITABLE

    // Reserved bits and the optional DCCM write-readback control.
    li t0, 0x6b2
    check_write t0
    li t0, -1
    check_write t0
    check_write zero

    li t0, 1
1:
    check_write t0
    slli t0, t0, 1
    bnez t0, 1b

    check_write s0
    bnez s2, trap
    li a0, 0xff
    j finish

.balign 4
trap:
    li a0, 1
finish:
    li t0, 0xd0580000
    sb a0, 0(t0)
    j finish

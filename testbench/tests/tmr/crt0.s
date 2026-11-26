# SPDX-License-Identifier: Apache-2.0

#include "defines.h"

.section .text.init
.align 4
.global _start
_start:

        // Set trap handler
        la x1, _trap
        csrw mtvec, x1

// enable caching, except region 0xd
        li t0, 0x59555555
        csrw 0x7c0, t0

        la sp, STACK

        call main

        # Map exit code of main() to command to be written to tohost
        snez a0, a0
        bnez a0, _finish
        li   a0, 0xFF

.global _finish
_finish:
        la t0, tohost
        sb a0, 0(t0) // DemoTB test termination
        li a0, 1
        sw a0, 0(t0) // Whisper test termination
        beq x0, x0, _finish
        .rept 10
        nop
        .endr

.align 4
_trap:
    li a0, 1 # failure
    j _finish

.section .data.io
.global tohost
tohost: .word 0

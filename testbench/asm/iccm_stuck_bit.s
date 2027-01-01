// SPDX-License-Identifier: Apache-2.0
//
// A stuck bit in the ICCM must not hang the core, with any number of banks.
//
// For each of 16 consecutive ICCM words: write the word with one wrong bit, then
// block all further writes to the ICCM RAM. The corrected word never gets there,
// so every read returns the wrong bit, as with a stuck bit. The core can only get
// past this word with the copy in a redundant row (el2_ifu_iccm_mem.sv).
// Otherwise it corrects and fetches the word again without end, and the test
// stops at the maximum cycle count.
//
// 16 words cover all banks for every value of iccm_num_banks (2, 4, 8 and 16).

#include "defines.h"
#include "tb.h"

#define INJECT_ICCM_SINGLE_BIT  0xe0
#define DISABLE_ERROR_INJECTION 0xe4
#define INJECT_ICCM_WREN_FAULT  0xe6
#define DISABLE_ICCM_FAULT      0xe8

#define NUM_WORDS 16

    .set    mrac, 0x7c0
    .set    miccmect, 0x7f1

.macro tb_command command
    li t0, \command
    sb t0, 0(s0)
    fence
.endm

.option norvc                   // one instruction per ICCM word
.section .text
.global _start
_start:
    li s0, STDOUT
    la t0, fail
    csrw mtvec, t0
    li t0, 0x5f555555
    csrw mrac, t0
    li s1, RV_ICCM_SADR

    la t1, iccm_code
    la t2, iccm_code_end
    mv t3, s1
copy:
    lw t0, 0(t1)
    sw t0, 0(t3)
    addi t1, t1, 4
    addi t3, t3, 4
    bltu t1, t2, copy
    fence

    lw s2, iccm_code            // all words under test hold the same instruction
    mv s3, s1                   // address of the word under test
    li s4, NUM_WORDS            // words left
next_word:
    tb_command INJECT_ICCM_SINGLE_BIT
    sw s2, 0(s3)
    fence
    tb_command DISABLE_ERROR_INJECTION
    tb_command INJECT_ICCM_WREN_FAULT
    fence.i

    csrr s5, miccmect
    li a0, 0
    jalr s1
    li t0, NUM_WORDS
    bne a0, t0, fail
    csrr t0, miccmect
    beq t0, s5, fail            // the core did not see the wrong bit

    tb_command DISABLE_ICCM_FAULT
    sw s2, 0(s3)                // repair the word
    fence
    addi s3, s3, 4
    addi s4, s4, -1
    bnez s4, next_word

    li a0, 0xff
    j finish

.balign 4
fail:
    li a0, 1
finish:
    sb a0, 0(s0)
1:  j 1b

// Runs from the ICCM.
.balign 4
iccm_code:
    .rept NUM_WORDS
    addi a0, a0, 1
    .endr
    ret
    .rept 15                    // the core fetches past the ret
    nop
    .endr
iccm_code_end:

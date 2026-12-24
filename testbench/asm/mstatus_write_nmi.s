// SPDX-License-Identifier: Apache-2.0

#include "common.s"

#define MCAUSE_NMI          0x00000000
#define MSTATUS_MPRV_BIT    17
#define MSTATUS_MPRV        (1 << MSTATUS_MPRV_BIT)
#define MSTATUS_MPP_M       0x1800
#define NUM_TRIALS          16  // number of entries in the two .irp lists in main

// A csrs or csrc of mstatus.MPRV that commits in the cycle an NMI is taken must
// not be lost. The NMI is swept over a chain that toggles MPRV, and the handler
// checks MPRV against the number of chain instructions retired before mepc.

.macro trial mprv, first, second, nops
    la x9, 1f
    la x10, 2f
    li x5, \mprv                // MPRV before the chain
    li x2, MSTATUS_MPP_M | (\mprv << MSTATUS_MPRV_BIT)
    csrs mstatus, x2
    li x2, TRIGGER_NMI
    li x3, STDOUT
    sw x2, 0(x3)
    .rept \nops
    nop
    .endr
1:
    .rept 12
    \first mstatus, x8
    \second mstatus, x8
    .endr
    j fail
2:
.endm

.balign 256
nmi_handler:
    csrr x6, mstatus
    csrc mstatus, x8            // mret sets MPP to U, so clear MPRV before the next store
    csrr t3, mcause
    li t4, MCAUSE_NMI
    bne t3, t4, fail            // any other trap is an error
    addi s2, s2, 1              // increase number of NMIs taken
    csrr t3, mepc
    bleu t3, x9, 1f             // taken before the chain
    sub t3, t3, x9
    srli t3, t3, 2              // number of chain instructions retired
    xor x5, x5, t3
1:
    srli x6, x6, MSTATUS_MPRV_BIT
    xor x6, x6, x5
    andi x6, x6, 1
    bnez x6, fail
    csrw mepc, x10
    mret

main:
    mv s2, zero                 // number of NMIs taken
    li x8, MSTATUS_MPRV
    la x2, nmi_handler
    csrw mtvec, x2
    ori x2, x2, LOAD_NMI_ADDR
    li x3, STDOUT
    sw x2, 0(x3)
    .irp n, 0, 1, 2, 3, 4, 5, 6, 7
    trial 0, csrs, csrc, \n
    .endr
    .irp n, 0, 1, 2, 3, 4, 5, 6, 7
    trial 1, csrc, csrs, \n
    .endr
    li t0, NUM_TRIALS
    bne s2, t0, fail            // check that exactly NUM_TRIALS NMIs occurred
    j _finish

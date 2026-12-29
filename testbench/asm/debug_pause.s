// SPDX-License-Identifier: Apache-2.0

#include "common.s"

// Debugging a program that executes a PAUSE. The testbench halts the core during
// the PAUSE, copies s0 to x2 with abstract commands, writes a longer count to mcpc
// and single-steps the code after it. The halt must hold the PAUSE counter, and
// since that counter shares its register with the CSR write data, the stepped CSR
// instructions must still commit their own data.

#define MITCNT0         0x7d2
#define MITB0           0x7d3
#define MITCTL0         0x7d4
#define MITCTL0_RUN     0x5         // enable, pause_en
#define MCPC            0x7c2
#define PAUSE_CYCLES    2000
#define DEBUG_CYCLES    3000        // written to mcpc by the testbench during the halt

main:
    li s0, 0x00ff00f0
    csrw mscratch, s0
    li a1, 0x1
    li a2, 0xf0
    li a3, 0x12345678
    li x2, -1
    csrw MITB0, x2
    li x2, 0xdeadbee0
    csrrw x4, mepc, x2              // leave other data in the CSR write register

    li x2, 0xA2
    li x3, STDOUT
    li a4, PAUSE_CYCLES
    li a5, MITCTL0_RUN
    csrw MITCNT0, zero
    csrw MITCTL0, a5
    sw x2, 0(x3)
    li x2, 0
    csrw MCPC, a4                   // halted in here, stepped from here on
    csrs mscratch, a1
    csrr s1, mscratch
    csrc mscratch, a2
    csrr s2, mscratch
    csrrw s3, mscratch, a3
    csrr s4, mscratch
    nop
    nop
    csrr s5, MITCNT0

    bne x2, s0, fail                // abstract commands during the PAUSE
    li a4, DEBUG_CYCLES
    bltu s5, a4, fail               // the timer stops in the halt, so the whole new count must have run
    li x4, 0x00ff00f1
    bne s1, x4, fail
    li x4, 0x00ff0001
    bne s2, x4, fail
    bne s3, x4, fail
    bne s4, a3, fail
    j _finish

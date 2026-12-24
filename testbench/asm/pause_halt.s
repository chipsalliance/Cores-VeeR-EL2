// SPDX-License-Identifier: Apache-2.0

#include "common.s"

#define MCAUSE_INT_TIMER0   0x8000001d
#define MIE_MITIE0          0x20000000
#define MITCNT0             0x7d2
#define MITB0               0x7d3
#define MITCTL0             0x7d4
#define MITCTL0_RUN         0x7     // enable, halt_en, pause_en
#define MCPC                0x7c2
#define MPMC                0x7c6
#define MPMC_HALT           0x1
#define MCGC                0x7f8
#define MCGC_MISC_OVERRIDE  0x100   // keep the core clock running
#define TRIGGER_PMU_HALT    0x8c    // halt request, then a run request after 100 cycles
#define PMU_HALT_CYCLES     100
#define WAKE_CYCLES         300
#define MAX_PAUSE           64

// A PAUSE that runs out while the core enters the Halted state must not
// restart it. The PAUSE length is swept so that the counter reaches 0 before,
// during and after the halt entry, for a firmware and for a PMU halt request.

.balign 256
timer_handler:
    csrr t3, mcause
    li t4, MCAUSE_INT_TIMER0
    bne t3, t4, fail            // any other trap is an error
    addi s2, s2, 1              // increase number of interrupts taken
    csrr t3, mepc
    bne t3, x9, fail            // the core must not run on before the wake-up
    csrw mie, zero
    csrw MITCTL0, zero
    csrw mepc, x10
    mret

main:
    la x2, timer_handler
    csrw mtvec, x2
    li x2, MCGC_MISC_OVERRIDE
    csrw MCGC, x2               // gated clocks would hide a restart

    // Firmware halt, woken up by the internal timer
    la x9, 2f
    la x10, 3f
    li x8, MIE_MITIE0
    li s2, 0                    // number of interrupts taken
    li s3, 1                    // PAUSE length
    li s4, MAX_PAUSE
    li x2, WAKE_CYCLES
    csrw MITB0, x2
.balign 32
1:
    csrw MITCNT0, zero
    csrw mie, x8
    csrw MITCTL0, MITCTL0_RUN
.balign 8                       // fetch both writes together, so that PAUSE starts before the halt
    csrw MPMC, MPMC_HALT
    csrw MCPC, s3
2:
    .rept 8
    nop
    .endr
    j fail
3:
    addi s3, s3, 1
    bleu s3, s4, 1b
    bne s2, s4, fail            // check that exactly MAX_PAUSE interrupts occurred

    // PMU halt request, the core must be stopped for PMU_HALT_CYCLES in one go
    li x3, STDOUT
    li x2, TRIGGER_PMU_HALT
    li x4, PMU_HALT_CYCLES
    li s3, 1
    li x5, -1
    csrw MITB0, x5
.balign 32
4:
    li x5, 0                    // previous timer value
    li t3, 64                   // number of poll cycles to see the halt
    csrw MITCNT0, zero
    csrw MITCTL0, MITCTL0_RUN
    sw x2, 0(x3)
    csrw MCPC, s3
5:
    csrr x6, MITCNT0
    sub x7, x6, x5
    mv x5, x6
    bgeu x7, x4, 6f
    addi t3, t3, -1
    bnez t3, 5b
    j fail
6:
    csrw MITCTL0, zero
    addi s3, s3, 1
    bleu s3, s4, 4b
    j _finish

// WFI must trap only in U-mode with TW=1.
#include "defines.h"
#include "tb.h"

.option norvc
.section .text
.global _start
_start:
    la t0, fail
    csrw mtvec, t0
    li t0, (1 << 21)
    csrc mstatus, t0
    wfi                         // M-mode, TW=0: must not trap.

#ifdef RV_USER_MODE
    csrs mstatus, t0
    wfi                         // M-mode, TW=1: must not trap.
    la t0, handler
    csrw mtvec, t0
    // Permit U-mode instruction fetches and the failure mailbox store.
    li t0, -1
    csrw pmpaddr0, t0
    li t0, 0x1f
    csrw pmpcfg0, t0
    li t0, (1 << 21)
    csrs mstatus, t0
    li t0, (3 << 11)
    csrc mstatus, t0             // MPP = U
    la t0, user_wfi
    csrw mepc, t0
    mret

user_wfi:
    wfi                         // U-mode, TW=1: must trap.
    j fail                      // Fail if WFI retires without a trap.

machine_resume:
    la t0, fail
    csrw mtvec, t0              // Any subsequent trap is unexpected.
    li t0, (1 << 21) | (3 << 11)
    csrc mstatus, t0             // TW=0, MPP=U.
    la t0, user_wfi_tw_clear
    csrw mepc, t0
    mret

user_wfi_tw_clear:
    wfi                         // U-mode, TW=0: must not trap.
#endif
    li a0, 0xff
    j finish

#ifdef RV_USER_MODE
.balign 4
handler:
    csrr t0, mcause
    li t1, 2                    // Illegal instruction, not an interrupt.
    bne t0, t1, fail
    csrr t0, mepc
    la t1, user_wfi
    bne t0, t1, fail
    csrr t0, mtval
    li t1, 0x10500073          // Expected mtval: WFI instruction encoding.
    bne t0, t1, fail
    csrr t0, mstatus
    li t1, (3 << 11)
    and t0, t0, t1
    bnez t0, fail               // Previous privilege must be U.
    li t0, (3 << 11)
    csrs mstatus, t0             // Return to M-mode to clear TW.
    la t0, machine_resume
    csrw mepc, t0
    mret
#endif
fail:
    li a0, 1
finish:
    li t0, STDOUT
    sb a0, 0(t0)
1:  j 1b

// Check that mstatus.TW is writable with U-mode support, otherwise reads zero.
#include "defines.h"
#include "tb.h"

.section .text
.global _start
_start:
    la t0, fail
    csrw mtvec, t0
    li t0, (1 << 21)
    csrs mstatus, t0
    csrr t1, mstatus
    and t1, t1, t0
#ifdef RV_USER_MODE
    bne t1, t0, fail
#else
    bnez t1, fail
#endif
    csrc mstatus, t0
    csrr t1, mstatus
    and t1, t1, t0
    bnez t1, fail
    li a0, 0xff
    j finish

.balign 4
fail:
    li a0, 1
finish:
    li t0, STDOUT
    sb a0, 0(t0)
1:  j 1b

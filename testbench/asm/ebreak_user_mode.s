// SPDX-License-Identifier: Apache-2.0

#include "common.s"

// dcsr.ebreaku is hardwired to 0, so with dcsr.ebreakm set by a debugger an
// ebreak in U-mode must still raise a breakpoint exception to M-mode instead
// of entering Debug Mode.

main:
    // have the testbench set dcsr.ebreakm through the Debug Module
    li x2, 0xA1
    li x3, STDOUT
    sw x2, 0(x3)
    // x2 becomes nonzero once dcsr is written
    li x2, 0
1:
    beqz x2, 1b

    // PMP entry 0: TOR over the whole address space, RWX, for U-mode
    li x2, -1
    csrw pmpaddr0, x2
    li x2, 0x0f
    csrw pmpcfg0, x2

    // ebreak in U-mode; the handler checks mcause/mscause and returns to
    // ok in U-mode, which returns to _finish
    li x4, 0x3
    li x5, 0x2
    la x1, _finish
    li x2, 0x1800
    csrc mstatus, x2
    la x2, user_ebreak
    csrw mepc, x2
    mret

user_ebreak:
    ebreak
    j fail

// SPDX-License-Identifier: Apache-2.0

// Debug halts during a pause. After each halt, the core has to resume behind the write to mcpc.
// The stores keep the LSU bus busy while the core takes the halt. Their number changes the timing.
// The core clock only stops in builds with clock gates (fpga_optimize=0).

#include "common.s"

#define CMD_HALT 0xa0               // command of tb_top.sv: halt the core through mpc_debug_halt_req and run it again

main:
    li x3, STDOUT
    la x7, buffer
    li x5, CMD_HALT
    li x6, 100
    li x9, 0                        // number of pauses
    sw x5, 0(x3)                    // This halt takes place before the first pause.
.rept 100
    nop
.endr
.irp stores, 0, 1, 2, 3, 4
.balign 64                          // one cache line
    addi x9, x9, 1
    li x8, \stores + 1
    bne x9, x8, fail                // The core came back after it had resumed at an old address.
    sw x5, 0(x3)
.rept \stores
    sw x0, 0(x7)
.endr
    csrw 0x7c2, x6                  // mcpc
.endr
    j _finish

.balign 8
buffer:
    .dword 0

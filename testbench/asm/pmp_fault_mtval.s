# PMP:
#   * entry0: NAPOT [0x80020000,+8) RW
#   * entry1: NAPOT code (0x80000000, 64 KiB) RX
#   * entry2: NAPOT mailbox RW
#     pmpcfg0 = 0x001b1d1b
# T1 lw  6(D)  second half 0x80020008.. denied  -> expect mcause 5, mtval 0x80020008
# T2 sw  6(D)  same bytes                       -> expect mcause 7, mtval 0x80020008
# T3 lw -2(D)  first half 0x8001fffe denied     -> expect mcause 5, mtval 0x8001fffe (control)
# T4 lw  4(D)  inside entry 0, no trap (control) -> traps stay at 3

#include "common.s"
#define NAPOT(base, size) (((base) >> 2) | (((size) >> 3) - 1))

.option norvc
.section .text

.macro PUTC c
    li    t6, STDOUT
    li    t5, \c
    sb    t5, 0(t6)
.endm

/* print " <label>=<hex of reg>" ; label is a string literal */
.macro PRINT_KV label, reg
    mv    a6, \reg
    la    a7, 9001f
    jal   ra, puts
    jal   ra, print_hex
    j     9003f
9001: .asciz "\label"
    .balign 4
9003:
.endm

main:
    la    t0, pmp_fault_handler
    csrw  mtvec, t0
    li    s0, 0                         # trap count
    li    s1, 0                         # last mcause
    li    s2, 0                         # last mtval

    li    t0, NAPOT(0x80020000, 8)
    csrw  pmpaddr0, t0
    li    t0, NAPOT(0x80000000, 0x10000)
    csrw  pmpaddr1, t0
    li    t0, NAPOT(0xd0580000, 0x1000)
    csrw  pmpaddr2, t0
    li    t0, 0x001b1d1b
    csrw  pmpcfg0, t0
    fence.i

    li    t0, 0x1800                 # mstatus.MPP = U (switch to user mode after mret)
    csrc  mstatus, t0
    la    t0, user_code
    csrw  mepc, t0
    mret

/* trap handler: count, record the LAST mcause/mtval/mepc, skip the (4-byte) faulting instruction */
.balign 4
pmp_fault_handler:
    addi  s0, s0, 1
    csrr  s1, mcause
    csrr  s2, mtval
    csrr  s11, mepc
    addi  t2, s11, 4
    csrw  mepc, t2
    mret

.balign 8
user_code:                           # U-mode. s0 = trap count, s1/s2 = last mcause/mtval
    li    t0, 0x80020000             # PMP0 region: 0x8002_0000 - 0x8002_0008

# Load 4 bytes from 0x8002_0006 -> [0x8002_0006, 0x8002_0007, 0x8002_0008, 0x8002_0009]
# Bytes 0x8002_0008 and 0x8002_0009 are outside of PMP0 region
    lw    a0, 6(t0)                  # T1 (expect load access fault, mcause=5)
    mv    s3, s1                     # s3 = mcause
    mv    s4, s2                     # s4 = mtval (expected value: 0x8002_0008)

    sw    a0, 6(t0)                  # T2 (expect store access fault, mcause=7)
    mv    s5, s1                     # s5 = mcause
    mv    s6, s2                     # s6 = mtval (expected value: 0x8002_0008)

# Load 4 bytes from 0x8001_FFFE -> [0x8001_FFFE, 0x8001_FFFF, 0x8002_0000, 0x8002_0001]
# Bytes 0x8001_FFFE and 0x8001_FFFF are outside of PMP0 region
    lw    a0, -2(t0)                 # T3 (control: expect load access fault, mcause=5)
    mv    s7, s1                     # s7 = mcause
    mv    s8, s2                     # s8 = mtval (expected value: 0x8001_FFFE)

    mv    s9, s0                     # number of traps after T3

    lw    a0, 4(t0)                  # T4 (control, no trap)
    mv    s10, s0                    # traps after T4

    PRINT_KV "FINAL T1_lw_D+6_mcause=", s3
    PRINT_KV " T1_mtval=", s4
    PUTC  10
    PRINT_KV "FINAL T2_sw_D+6_mcause=", s5
    PRINT_KV " T2_mtval=", s6
    PUTC  10
    PRINT_KV "FINAL T3_lw_D-2_mcause=", s7
    PRINT_KV " T3_mtval=", s8
    PUTC  10
    PRINT_KV "FINAL traps_after_T3=", s9
    PRINT_KV " traps_after_T4=", s10
    PUTC  10

    # Self-check the reported cause/address and expected trap count.
    li    a1, 5
    bne   s3, a1, fail
    li    a1, 0x80020008
    bne   s4, a1, fail

    li    a1, 7
    bne   s5, a1, fail
    li    a1, 0x80020008
    bne   s6, a1, fail

    li    a1, 5
    bne   s7, a1, fail
    li    a1, 0x8001fffe
    bne   s8, a1, fail

    li    a1, 3
    bne   s9, a1, fail
    bne   s10, a1, fail
    j     _finish

/* puts: print NUL-terminated string at a7 (preserves a6) */
puts:
    li    t6, STDOUT
1:  lbu   t5, 0(a7)
    beqz  t5, 2f
    sb    t5, 0(t6)
    addi  a7, a7, 1
    j     1b
2:  ret

# Print a6 as eight lowercase hexadecimal digits.
print_hex:
    li    t6, STDOUT
    li    t5, 28
1:  srl   t4, a6, t5
    andi  t4, t4, 0xf
    li    t3, 10
    blt   t4, t3, 2f
    addi  t4, t4, 'a' - 10
    j     3f
2:  addi  t4, t4, '0'
3:  sb    t4, 0(t6)
    addi  t5, t5, -4
    bgez  t5, 1b
    ret

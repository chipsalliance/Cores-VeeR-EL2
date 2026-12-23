/* SPDX-License-Identifier: Apache-2.0
 *
 * DCCM write readback across core clock gating
 *
 * 1. Back-to-back stores, the last one with an injected write-skip fault, then a core pause
 *    (MCPC). DMI 0x48 is read while the core clock is gated and must already hold the fault,
 *    and `dccm_write_readback_error` must pulse exactly once (#639).
 * 2. A DMI W1C of 0x48 issued while the core clock is gated must clear the fault, and a new
 *    fault must be captured after it (#638).
 */

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <defines.h>

extern volatile uint32_t tohost;

#define MAILBOX_CMD_ARM_WR_SKIP      0xB0u
#define MAILBOX_CMD_DMI_READ         0xB1u
#define MAILBOX_CMD_DMI_WRITE        0xB2u
#define MAILBOX_CMD_GET_PULSES       0xB4u
#define MAILBOX_CMD_DMI_GATED        0xBAu
#define MAILBOX_CMD_RDBK_COUNTERS    0xBBu

#define DMI_GATED_W1C             0u
#define DMI_GATED_READ            1u
#define COUNTER_RESET             0u
#define COUNTER_GATED_TIMEOUTS    16u

#define DMI_REG_DMCONTROL         0x10u
#define DMI_REG_DCCM_STATUS       0x48u
#define STATUS_VALID              0x80000000u
#define STATUS_ADDR_MASK          ((1u << RV_DCCM_BITS) - 1u)

#define DCCM_SADDR                ((uint32_t)RV_DCCM_SADR)
#define DCCM_ARENA_OFFSET         (1u << (RV_DCCM_BITS - 1))
#define DCCM_TEST_BASE            (DCCM_SADDR + DCCM_ARENA_OFFSET)

#define COMM_SCRATCHPAD_ADDR      (DCCM_TEST_BASE + 0x0C00u)
#define COMM_HANDSHAKE_ADDR       (DCCM_TEST_BASE + 0x0C04u)
#define TARGET_ADDR               (DCCM_TEST_BASE + 0x0400u)
#define TARGET2_ADDR              (DCCM_TEST_BASE + 0x0440u)

#define PAUSE_CYCLES              256u

static volatile uint32_t g_fill[3];

static volatile uint32_t *const kScratchpad = (volatile uint32_t *)COMM_SCRATCHPAD_ADDR;
static volatile uint32_t *const kHandshake  = (volatile uint32_t *)COMM_HANDSHAKE_ADDR;

static uint32_t g_seq_id = 0;

static void fail(void) {
  tohost = 1;
  while (true) {
  }
}

void __attribute__((interrupt("machine"))) trap_handler(void) {
  uint32_t mcause;
  __asm__ volatile("csrr %0, mcause" : "=r"(mcause));
  printf("[FAIL] Unexpected trap, mcause=0x%08x\n", mcause);
  fail();
}

static uint32_t post_tb_command(uint8_t cmd, uint8_t subcmd) {
  g_seq_id++;
  tohost = (g_seq_id << 16) | ((uint32_t)(subcmd & 0x7Fu) << 8) | (uint32_t)cmd;
  return g_seq_id;
}

static void wait_tb_command(uint32_t seq) {
  while (*kHandshake != seq) {
  }
}

static uint32_t send_tb_command(uint8_t cmd, uint8_t subcmd) {
  wait_tb_command(post_tb_command(cmd, subcmd));
  return *kScratchpad;
}

static inline uint32_t dmi_read(uint8_t addr) {
  return send_tb_command(MAILBOX_CMD_DMI_READ, addr);
}

static inline void dmi_write(uint8_t addr) {
  (void)send_tb_command(MAILBOX_CMD_DMI_WRITE, addr);
}

static inline uint32_t pulse_count(void) {
  return send_tb_command(MAILBOX_CMD_GET_PULSES, 0);
}

static inline void pause_core(uint32_t cycles) {
  __asm__ volatile("csrw 0x7c2, %0" : : "r"(cycles) : "memory");
}

static uint32_t fault_status(void) {
  return dmi_read(DMI_REG_DCCM_STATUS);
}

static bool status_is(uint32_t status, uint32_t addr) {
  return (status & STATUS_VALID) && ((status & STATUS_ADDR_MASK) == ((addr - DCCM_SADDR) & STATUS_ADDR_MASK));
}

#define BURST_THEN_PAUSE(PRE)                                                       \
  __asm__ volatile(PRE "sw %1, 0(%0)\n\tcsrw 0x7c2, %2"                             \
                   :                                                                \
                   : "r"(target), "r"(value), "r"(PAUSE_CYCLES), "r"(g_fill)        \
                   : "memory")

static void faulty_burst_then_pause(volatile uint32_t *target, uint32_t value, uint32_t n) {
  switch (n) {
    case 0: BURST_THEN_PAUSE(""); break;
    case 1: BURST_THEN_PAUSE("sw %1, 0(%3)\n\t"); break;
    case 2: BURST_THEN_PAUSE("sw %1, 0(%3)\n\tsw %1, 4(%3)\n\t"); break;
    default: BURST_THEN_PAUSE("sw %1, 0(%3)\n\tsw %1, 4(%3)\n\tsw %1, 8(%3)\n\t"); break;
  }
}

int main(void) {
  volatile uint32_t *target = (volatile uint32_t *)TARGET_ADDR;
  volatile uint32_t *target2 = (volatile uint32_t *)TARGET2_ADDR;

  *kScratchpad = 0u;
  *kHandshake = 0u;
  __asm__ volatile("fence rw, rw" ::: "memory");

  dmi_write(DMI_REG_DMCONTROL);
  (void)send_tb_command(MAILBOX_CMD_RDBK_COUNTERS, COUNTER_RESET);

  printf("[TEST] Fault captured before the core clock is gated (#639)\n");
  for (uint32_t n = 0; n <= 3; n++) {
    *target = 0u;
    __asm__ volatile("fence rw, rw" ::: "memory");
    uint32_t pulses = pulse_count();
    (void)send_tb_command(MAILBOX_CMD_ARM_WR_SKIP, 0);
    uint32_t seq = post_tb_command(MAILBOX_CMD_DMI_GATED, DMI_GATED_READ);
    __asm__ volatile("fence rw, rw" ::: "memory");
    faulty_burst_then_pause(target, 0xA5A50000u | n, n);
    wait_tb_command(seq);
    uint32_t gated_status = *kScratchpad;
    if (!status_is(gated_status, TARGET_ADDR)) {
      printf("[FAIL] n=%u: 0x48 read while gated = 0x%08x\n", n, gated_status);
      fail();
    }
    uint32_t delta = pulse_count() - pulses;
    if (delta != 1u) {
      printf("[FAIL] n=%u: dccm_write_readback_error high for %u cycles\n", n, delta);
      fail();
    }
    dmi_write(DMI_REG_DCCM_STATUS);
    if (fault_status() & STATUS_VALID) {
      printf("[FAIL] n=%u: W1C did not clear the fault\n", n);
      fail();
    }
  }
  printf("[PASS] Fault captured before gating, one error pulse, for 0..3 leading stores\n");

  printf("[TEST] W1C of 0x48 while the core clock is gated (#638)\n");
  *target = 0u;
  __asm__ volatile("fence rw, rw" ::: "memory");
  (void)send_tb_command(MAILBOX_CMD_ARM_WR_SKIP, 0);
  *target = 0x5A5A5A5Au;
  __asm__ volatile("fence rw, rw" ::: "memory");
  if (!status_is(fault_status(), TARGET_ADDR)) {
    printf("[FAIL] fault not captured\n");
    fail();
  }
  uint32_t seq = post_tb_command(MAILBOX_CMD_DMI_GATED, DMI_GATED_W1C);
  pause_core(PAUSE_CYCLES);
  wait_tb_command(seq);
  if (fault_status() & STATUS_VALID) {
    printf("[FAIL] W1C while gated did not clear the fault\n");
    fail();
  }
  *target2 = 0u;
  __asm__ volatile("fence rw, rw" ::: "memory");
  (void)send_tb_command(MAILBOX_CMD_ARM_WR_SKIP, 0);
  *target2 = 0x3C3C3C3Cu;
  __asm__ volatile("fence rw, rw" ::: "memory");
  if (!status_is(fault_status(), TARGET2_ADDR)) {
    printf("[FAIL] no new fault captured after the gated W1C\n");
    fail();
  }
  printf("[PASS] W1C while gated cleared the fault and re-armed capture\n");

  if (send_tb_command(MAILBOX_CMD_RDBK_COUNTERS, COUNTER_GATED_TIMEOUTS) != 0u) {
    printf("[FAIL] core clock was not gated for every gated DMI access\n");
    fail();
  }

  return 0;
}

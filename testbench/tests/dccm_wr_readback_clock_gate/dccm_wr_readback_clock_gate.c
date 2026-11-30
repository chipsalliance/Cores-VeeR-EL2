/* SPDX-License-Identifier: Apache-2.0
 *
 * DCCM write readback across core clock gating
 *
 * 1. A store with an injected write-skip fault, `n` more stores, then a core pause (MCPC).
 *    The fault must be captured in DMI 0x48.
 * 2. A DMI W1C of 0x48 issued while the core is paused and its clock is gated must clear
 *    the fault (#638).
 *
 * The tb also asserts that the core clock runs in every readback compare cycle and in the
 * cycle of a DMI clear (#638, #639).
 */

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <defines.h>

extern volatile uint32_t tohost;

#define MAILBOX_CMD_ARM_WR_SKIP      0xB0u
#define MAILBOX_CMD_DMI_READ         0xB1u
#define MAILBOX_CMD_DMI_WRITE        0xB2u
#define MAILBOX_CMD_DMI_W1C_GATED    0xBAu

#define DMI_REG_DMCONTROL         0x10u
#define DMI_REG_DCCM_STATUS       0x48u

#define DCCM_SADDR                ((uint32_t)RV_DCCM_SADR)
#define DCCM_ARENA_OFFSET         (1u << (RV_DCCM_BITS - 1))
#define DCCM_TEST_BASE            (DCCM_SADDR + DCCM_ARENA_OFFSET)

#define COMM_SCRATCHPAD_ADDR      (DCCM_TEST_BASE + 0x0C00u)
#define COMM_HANDSHAKE_ADDR       (DCCM_TEST_BASE + 0x0C04u)
#define TARGET_ADDR               (DCCM_TEST_BASE + 0x0400u)
#define FILLER_ADDR               (DCCM_TEST_BASE + 0x0480u)

#define PAUSE_CYCLES              256u
#define NUM_FILLERS               8u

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

static inline void pause_core(uint32_t cycles) {
  __asm__ volatile("csrw 0x7c2, %0" : : "r"(cycles) : "memory");
}

static bool fault_valid(void) {
  return (dmi_read(DMI_REG_DCCM_STATUS) & 0x80000000u) != 0u;
}

static void faulty_store_then_pause(volatile uint32_t *target, uint32_t value, uint32_t n) {
  volatile uint32_t *filler = (volatile uint32_t *)FILLER_ADDR;
  (void)send_tb_command(MAILBOX_CMD_ARM_WR_SKIP, 0);
  *target = value;
  for (uint32_t i = 0; i < n; i++) {
    filler[i] = value + i;
  }
  pause_core(PAUSE_CYCLES);
}

int main(void) {
  volatile uint32_t *target = (volatile uint32_t *)TARGET_ADDR;

  *kScratchpad = 0u;
  *kHandshake = 0u;
  __asm__ volatile("fence rw, rw" ::: "memory");

  dmi_write(DMI_REG_DMCONTROL);

  printf("[TEST] Fault capture when the core pauses right after a faulty store\n");
  for (uint32_t n = 0; n <= NUM_FILLERS; n++) {
    *target = 0u;
    __asm__ volatile("fence rw, rw" ::: "memory");
    faulty_store_then_pause(target, 0xA5A50000u | n, n);
    if (!fault_valid()) {
      printf("[FAIL] n=%u: fault not captured\n", n);
      fail();
    }
    dmi_write(DMI_REG_DCCM_STATUS);
    if (fault_valid()) {
      printf("[FAIL] n=%u: W1C did not clear the fault\n", n);
      fail();
    }
  }
  printf("[PASS] Fault captured for 0..%u trailing stores\n", NUM_FILLERS);

  printf("[TEST] W1C of 0x48 while the core clock is gated (#638)\n");
  *target = 0u;
  __asm__ volatile("fence rw, rw" ::: "memory");
  (void)send_tb_command(MAILBOX_CMD_ARM_WR_SKIP, 0);
  *target = 0x5A5A5A5Au;
  __asm__ volatile("fence rw, rw" ::: "memory");
  if (!fault_valid()) {
    printf("[FAIL] fault not captured\n");
    fail();
  }
  uint32_t seq = post_tb_command(MAILBOX_CMD_DMI_W1C_GATED, 0);
  pause_core(PAUSE_CYCLES);
  wait_tb_command(seq);
  if (*kScratchpad != 0u) {
    printf("[FAIL] core clock was never gated during the pause\n");
    fail();
  }
  if (fault_valid()) {
    printf("[FAIL] W1C while gated did not clear the fault\n");
    fail();
  }
  printf("[PASS] W1C while gated cleared the fault\n");

  return 0;
}

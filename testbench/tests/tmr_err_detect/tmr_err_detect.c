// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Antmicro <www.antmicro.com>

#include <stdio.h>
#include <stdint.h>

// ============================================================================

#define TMR_CNT_REG (*(volatile uint32_t *)0xD0580100u)
#define TMR_ACT_REG (*(volatile uint32_t *)0xD0580104u)

#define CMD_INJ_REG_ERR     0xB4

volatile uint32_t boot_count __attribute__((section(".dccm.persistent"))) = 0;
volatile uint32_t iter __attribute__((section(".dccm.persistent"))) = 0;
volatile uint32_t dcls_value __attribute__((section(".dccm.persistent"))) = 0;
extern volatile uint32_t tohost;

void inject_error_to_core(int reg_idx, int core) {
    tohost = (core << 16) | (reg_idx << 8) | CMD_INJ_REG_ERR;
}

// ============================================================================

int main () {
    int exp_tmr_cnt = 0;
    volatile uint32_t* dcls_value_ptr = (uint32_t*)(&dcls_value);

    boot_count++;
    printf("Booted\n");

    if (boot_count == 1) {
        printf("VeeR TMR test\n");
        dcls_value = 0xBAADF00D;
        __asm__ volatile("fence");
    }

    while (iter < 3) {
        __asm__ volatile(
          "add x16, %0, x0;"
          "lw x17, 0(x16);"
          "fence" : : "r"(dcls_value_ptr)
        );
        inject_error_to_core(17, iter);
        ++iter;
        __asm__ volatile("fence");
        __asm__ volatile(
          "add x16, %0, x0;"
          "sw x17, 0(x16)"
          : : "r"(dcls_value_ptr)
        );
        for (volatile int i = 0; i < 100; i++) asm volatile ("nop");
    }

    if (TMR_ACT_REG == 0x7) {
      if (boot_count != 1 ) {
        printf("Observed %d boots expected 1\n");
        return -1;
      } else if (TMR_CNT_REG != 3) {
        printf("Observed %d recoveries expected 3\n");
        return -1;
      } else if (dcls_value != 0xBAADF00D) {
        printf("Expected DCCM to contain 0xBAADF00D, got %x", dcls_value);
        return -1;
      }
    }
    if (TMR_ACT_REG == 0x3 || TMR_ACT_REG == 0x5 || TMR_ACT_REG == 0x6) {
      if (boot_count != 3 ) {
        printf("Observed %d boots expected 3\n", boot_count);
        return -1;
      } else if (TMR_CNT_REG != 0) {
        printf("Observed %d recoveries expected 0\n", TMR_CNT_REG);
        return -1;
      } else if (dcls_value != 0xBAADF00D) {
        printf("Expected DCCM to contain 0xBAADF00D, got %x", dcls_value);
        return -1;
      }
    }
    if (TMR_ACT_REG == 0x1 || TMR_ACT_REG == 0x2 || TMR_ACT_REG == 0x4) {
      if (boot_count != 1 ) {
        printf("Observed %d boots expected 1\n", boot_count);
        return -1;
      } else if (TMR_CNT_REG != 0) {
        printf("Observed %d recoveries expected 0\n", TMR_CNT_REG);
        return -1;
      } else if (dcls_value == 0xBAADF00D) {
        printf("Expected DCCM to be different from 0xBAADF00D, but got got %x", dcls_value);
        return -1;
      }
    }
    printf("Observed %d boot(s) and %d recoveries\n", boot_count, TMR_CNT_REG);
    return 0;
}

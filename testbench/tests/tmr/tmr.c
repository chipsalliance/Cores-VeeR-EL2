// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Antmicro <www.antmicro.com>

#include <stdio.h>
#include <stdint.h>

// ============================================================================

#define read_csr(csr) ({ \
    unsigned long res; \
    asm volatile ("csrr %0, " #csr : "=r"(res)); \
    res; \
})

#define write_csr(csr, val) { \
    asm volatile ("csrw " #csr ", %0" : : "r"(val)); \
}

#define TEST_RESULT_SUCCESS 0xFF
#define TEST_RESULT_FAILURE 0x01

// ============================================================================

#define TMR_CNT_REG (*(volatile uint32_t *)0xD0580100u)

#define CMD_SET_FAULTY_CORE 0xB0
#define CMD_MANUAL_RECOVERY 0xB2
#define CMD_INJ_FATAL_ERR   0xB3

volatile uint32_t boot_count __attribute__((section(".dccm.persistent"))) = 0;
extern volatile uint32_t tohost;

void set_faulty_core (int core) {
    tohost = (core << 8) | CMD_SET_FAULTY_CORE;
}

void trigger_manual_recovery() {
    tohost = CMD_MANUAL_RECOVERY;
}

void inject_fatal_error(int reg_idx) {
    tohost = (reg_idx << 8) | CMD_INJ_FATAL_ERR;
}

// ============================================================================

int main () {
    int tmr_cnt = TMR_CNT_REG;
    int exp_tmr_cnt = 0;

    boot_count++;
    printf("Booted\n");

    if (boot_count == 1) {
        printf("VeeR TMR test\n");

        if (tmr_cnt != exp_tmr_cnt) {
            printf("TMR recovery counter is non-zero at the test start\n");
            return -1;
        }

        printf("Initiating manual recovery\n");
        trigger_manual_recovery();
        for (volatile int i = 0; i < 100; i++) asm volatile ("nop");

        tmr_cnt = TMR_CNT_REG;
        if (tmr_cnt != ++exp_tmr_cnt) {
            printf("TMR counter did not increment after recovery sequence\n");
            return -1;
        }

        printf("Injecting fatal error into x17 and initiating manual recovery\n");
        inject_fatal_error(17); // x17 is used to pass 8th argument to the function
        trigger_manual_recovery();
        for (volatile int i = 0; i < 100; i++) asm volatile ("nop");

        printf("ERROR: Test reached finish without reset\n");
        return -1;
    } else if (boot_count == 2) {
        printf("Core was reset due to fatal error which was expected\n");
        return 0;
    }

    return 0;
}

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
#define TEST_RESULT_FAILURE 1

// ============================================================================

#define TMR_CNT_REG (*(volatile uint32_t *)0xD0580100u)

#define CMD_SET_FAULTY_CORE 0xB0
#define CMD_MANUAL_RECOVERY 0xB2

extern uint32_t tohost;

void set_faulty_core (int core) {
    tohost = (core << 8) | CMD_SET_FAULTY_CORE;
}

void trigger_manual_recovery () {
    tohost = CMD_MANUAL_RECOVERY;
}

// ============================================================================

int main () {
    int tmr_cnt = TMR_CNT_REG;
    int exp_tmr_cnt = 0;
    printf("VeeR TMR test\n");

    if (tmr_cnt != exp_tmr_cnt) {
        printf("TMR recovery counter is non-zero at the test start\n");
        return -1;
    }

    printf("Initiating manual recovery\n");
    trigger_manual_recovery();

    tmr_cnt = TMR_CNT_REG;
    if (tmr_cnt != ++exp_tmr_cnt) {
        printf("TMR counter did not increment after recovery sequence\n");
        return -1;
    }

    return 0;
}

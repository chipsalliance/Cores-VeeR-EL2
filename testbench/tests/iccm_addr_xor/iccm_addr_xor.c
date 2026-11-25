/* SPDX-License-Identifier: Apache-2.0
 * Copyright 2026 Google LLC
 *
 * ICCM Address-XOR Infection Feature Test (PR #481 / PR #489)
 * Author: Samip Modi (samipmodi@google.com)
 *
 * Test Intent:
 * 1. Clean ICCM execution with iccm_addr_xor enabled (address XOR cancels).
 * 2. Read Address Fault Injection (0xE5): Corrupted address during fetch causes XOR mismatch,
 *    triggering an instruction access fault / ECC error (mcause=0x1, mscause=0x1).
 * 3. Write Address Fault Injection (0xE5): Corrupted address during store causes XOR mismatch on read back.
 * 4. Write Enable Fault Injection (0xE6): Suppressed wren prevents valid XORed instruction storage.
 * 5. Access (ME/clken) Fault Injection (0xE7): Suppressed memory enable prevents valid instruction retrieval.
 */

#include <stdint.h>
#include <stdlib.h>
#include "defines.h"

// Hardware Configuration Requirement:
// Requires RV_ICCM_ADDR_XOR=1 in the hardware build (-set iccm_addr_xor=1).
// When enabled in veer.config, RV_ICCM_ADDR_XOR is emitted to defines.h.
#if !defined(RV_ICCM_ADDR_XOR) || (RV_ICCM_ADDR_XOR != 1)
#error "Configuration Mismatch: RV_ICCM_ADDR_XOR is not set to 1! Hardware ICCM address-XOR infection must be enabled (-set iccm_addr_xor=1)."
#endif

#define STDOUT_ADDR 0xD0580000
volatile char *stdout_reg = (char *)STDOUT_ADDR;

// Mailbox command protocols
#define TEST_PASSED              0xFF
#define TEST_FAILED              0x01
#define INJECT_ICCM_SINGLE_BIT   0xE0
#define INJECT_ICCM_DOUBLE_BIT   0xE1
#define DISABLE_ERROR_INJECTION  0xE4
#define INJECT_ICCM_ADDR_FAULT   0xE5
#define INJECT_ICCM_WREN_FAULT   0xE6
#define INJECT_ICCM_ACCESS_FAULT 0xE7
#define DISABLE_ICCM_FAULT       0xE8
#define DISABLE_DCCM_FAULT       0xEC
#define ICCM_DMA_32B_RD_EVEN     0xED
#define ICCM_DMA_32B_RD_ODD      0xEE
#define ICCM_DMA_32B_RD_OFF      0xEF

#define ICCM_BASE 0xEE000000

extern uintptr_t iccm_start, iccm_end;
extern int printf(const char* format, ...);
extern int putchar(int c);

volatile uint32_t boot_phase __attribute__((section(".data"))) = 0;
volatile uint32_t trap_count __attribute__((section(".data"))) = 0;
volatile uint32_t last_mcause __attribute__((section(".data"))) = 0;
volatile uint32_t last_mscause __attribute__((section(".data"))) = 0;
volatile uint32_t target_exec_count __attribute__((section(".data"))) = 0;

static inline uint32_t read_csr_miccmect(void) {
    uint32_t val;
    __asm__ volatile ("csrr %0, 0x7F1" : "=r" (val));
    return val;
}

static inline uint32_t read_csr_mcause(void) {
    uint32_t val;
    __asm__ volatile ("csrr %0, 0x342" : "=r" (val));
    return val;
}

static inline uint32_t read_csr_mscause(void) {
    uint32_t val;
    __asm__ volatile ("csrr %0, 0x7FF" : "=r" (val));
    return val;
}

static inline void clear_csr_causes(void) {
    __asm__ volatile ("csrw 0x342, x0");
    __asm__ volatile ("csrw 0x7FF, x0");
}

// Function located in ICCM section
void iccm_target_func(void) __attribute__ ((aligned(16), section(".iccm_data0")));
void iccm_target_func(void) {
    target_exec_count++;
}

void trap_handler(void) {
    last_mcause = read_csr_mcause();
    last_mscause = read_csr_mscause();
    trap_count++;
    clear_csr_causes();

    // Disable any active fault injection (redundant with crt0.s, for symmetry)
    putchar(DISABLE_ICCM_FAULT);
    putchar(DISABLE_DCCM_FAULT);
    putchar(DISABLE_ERROR_INJECTION);
    __asm__ volatile ("fence");

    printf("[TRAP] Caught exception mcause=0x%x, mscause=0x%x (trap_count=%u, phase=%u)\n",
           last_mcause, last_mscause, trap_count, boot_phase);

    if (last_mcause == 0x1 && last_mscause == 0x1) {
        printf("[TRAP] Verified expected ICCM ECC error on fault injection!\n");
    } else {
        printf("[TRAP] FAIL: Unexpected trap cause: mcause=0x%x mscause=0x%x\n", last_mcause, last_mscause);
        putchar(TEST_FAILED);
    }
}

void copy_code_to_iccm_dest(uint32_t dest_addr) {
    uint32_t *src = (uint32_t *)&iccm_start;
    uint32_t *dst = (uint32_t *)dest_addr;
    uint32_t *end = (uint32_t *)&iccm_end;

    printf("Copying ICCM code from 0x%x to 0x%x (size %u bytes)\n",
           (uintptr_t)src, (uintptr_t)dst, (uint32_t)((uintptr_t)end - (uintptr_t)src));
    while (src < end) {
        *dst++ = *src++;
    }
    __asm__ volatile ("fence.i");
}

// Exercise 64-bit dword, 32-bit even-word, and 32-bit odd-word ICCM DMA slave reads (Issue #550)
static int verify_iccm_dma_reads_with_xor(void) {
    volatile uint32_t *iccm_even     = (volatile uint32_t *)(ICCM_BASE + 0x080U);
    volatile uint32_t *iccm_odd      = (volatile uint32_t *)(ICCM_BASE + 0x094U);
    volatile uint32_t *iccm_dword_lo = (volatile uint32_t *)(ICCM_BASE + 0x0A0U);
    volatile uint32_t *iccm_dword_hi = (volatile uint32_t *)(ICCM_BASE + 0x0A4U);

    printf("\n[Phase 1a] Testing ICCM DMA slave reads (32b even/odd & 64b dword) with Address-XOR...\n");

    *iccm_even     = 0xCAFE1234U;
    *iccm_odd      = 0xBEEF5678U;
    *iccm_dword_lo = 0x13579BDFU;
    *iccm_dword_hi = 0x2468ACE0U;
    __asm__ volatile ("fence");
    for (int slp = 0; slp < 32; slp++) {
        __asm__ volatile ("nop");
    }

    uint32_t miccmect_before = read_csr_miccmect();

    // 1. 64-bit dword DMA read (`sz=3'b011`)
    uint32_t rd_dword_lo = *iccm_dword_lo;
    if (rd_dword_lo != 0x13579BDFU) {
        printf("FAIL [Phase 1a]: 64b dword DMA read mismatch: got 0x%08x\n", rd_dword_lo);
        return 1;
    }

    // 2. 32-bit even-word DMA read (`addr[2]=0, sz=3'b010`)
    putchar(ICCM_DMA_32B_RD_EVEN);
    __asm__ volatile ("fence");
    for (int slp = 0; slp < 16; slp++) {
        __asm__ volatile ("nop");
    }
    uint32_t rd_even = *iccm_even;
    if (rd_even != 0xCAFE1234U) {
        putchar(ICCM_DMA_32B_RD_OFF);
        printf("FAIL [Phase 1a]: 32b even DMA read mismatch: got 0x%08x\n", rd_even);
        return 1;
    }

    // 3. 32-bit odd-word DMA read (`addr[2]=1, sz=3'b010`)
    putchar(ICCM_DMA_32B_RD_ODD);
    __asm__ volatile ("fence");
    for (int slp = 0; slp < 16; slp++) {
        __asm__ volatile ("nop");
    }
    uint32_t rd_odd = *iccm_odd;
    __asm__ volatile ("fence");
    putchar(ICCM_DMA_32B_RD_OFF);
    __asm__ volatile ("fence");
    if (rd_odd != 0xBEEF5678U) {
        printf("FAIL [Phase 1a]: 32b odd DMA read mismatch: got 0x%08x\n", rd_odd);
        return 1;
    }

    uint32_t miccmect_after = read_csr_miccmect();
    if (miccmect_after != miccmect_before) {
        printf("FAIL [Phase 1a]: Unexpected ICCM SBE count change (%u -> %u)\n",
               miccmect_before, miccmect_after);
        return 1;
    }

    printf("PASS [Phase 1a]: Verified clean 32b even/odd & 64b dword ICCM DMA reads with Address-XOR.\n");
    return 0;
}

int main(void) {
    boot_phase++;

    printf("=====================================================\n");
    printf(" Starting ICCM Address-XOR Infection Feature Test\n");
    printf(" Phase: %u, Boot Count: %u, Trap Count: %u\n", boot_phase, boot_phase, trap_count);
    printf("=====================================================\n");

    if (boot_phase == 1) {
        // -------------------------------------------------------------
        // Phase 1: Baseline Clean Execution from ICCM (XOR must cancel)
        // -------------------------------------------------------------
        printf("\n[Phase 1] Testing clean ICCM execution with iccm_addr_xor enabled...\n");
        copy_code_to_iccm_dest(ICCM_BASE + 0x000);

        void (*func_clean)(void) = (void (*)(void))(ICCM_BASE + 0x000);
        uint32_t miccmect_before = read_csr_miccmect();
        func_clean();
        uint32_t miccmect_after = read_csr_miccmect();

        if (target_exec_count != 1) {
            printf("FAIL [Phase 1]: iccm_target_func failed to execute! count=%u\n", target_exec_count);
            putchar(TEST_FAILED);
            return 1;
        }

        if (miccmect_after != miccmect_before) {
            printf("FAIL [Phase 1]: Spurious ICCM ECC error detected! miccmect before=%u, after=%u\n",
                   miccmect_before, miccmect_after);
            putchar(TEST_FAILED);
            return 1;
        }
        printf("PASS [Phase 1]: Clean ICCM execution with Address-XOR successful (no ECC errors).\n");

        // -------------------------------------------------------------
        // Phase 1a: ICCM DMA Slave Read Word-Enable & De-XOR Check
        // -------------------------------------------------------------
        if (verify_iccm_dma_reads_with_xor() != 0) {
            putchar(TEST_FAILED);
            return 1;
        }

        // -------------------------------------------------------------
        // Phase 1b: ICCM Read Address Fault Injection (0xE5)
        // -------------------------------------------------------------
        printf("\n[Phase 1b] Testing ICCM Read Address Fault Injection (0xE5)...\n");
        copy_code_to_iccm_dest(ICCM_BASE + 0x100);

        void (*func_rd_fault)(void) = (void (*)(void))(ICCM_BASE + 0x100);
        printf("[Phase 1b] Executing from 0x%x with address fault (expecting ECC trap)...\n", (uint32_t)(ICCM_BASE + 0x100));
        putchar(INJECT_ICCM_ADDR_FAULT);
        __asm__ volatile ("fence");
        func_rd_fault();

        putchar(DISABLE_ICCM_FAULT);
        __asm__ volatile ("fence");
        printf("FAIL [Phase 1b]: Did not hit expected ECC trap on ICCM read address fault!\n");
        putchar(TEST_FAILED);
        return 1;

    } else if (boot_phase == 2) {
        // -------------------------------------------------------------
        // Phase 2: ICCM Write Address Fault Injection (0xE5)
        // -------------------------------------------------------------
        printf("\n[Phase 2] Verified Read Address Fault Trap (trap_count=%u).\n", trap_count);
        if (trap_count != 1) {
            printf("FAIL [Phase 2]: Expected trap_count=1, got %u\n", trap_count);
            putchar(TEST_FAILED);
            return 1;
        }
        printf("[Phase 2] Testing ICCM Write Address Fault Injection (0xE5)...\n");

        putchar(INJECT_ICCM_ADDR_FAULT);
        __asm__ volatile ("fence");
        copy_code_to_iccm_dest(ICCM_BASE + 0x200);
        putchar(DISABLE_ICCM_FAULT);
        __asm__ volatile ("fence");

        void (*func_wr_fault)(void) = (void (*)(void))(ICCM_BASE + 0x200);
        printf("[Phase 2] Executing from 0x%x (written with address fault, expecting ECC trap)...\n", (uint32_t)(ICCM_BASE + 0x200));
        func_wr_fault();

        printf("FAIL [Phase 2]: Did not hit expected ECC trap on ICCM write address fault!\n");
        putchar(TEST_FAILED);
        return 1;

    } else if (boot_phase == 3) {
        // -------------------------------------------------------------
        // Phase 3: ICCM Write Enable Fault Injection (0xE6)
        // -------------------------------------------------------------
        printf("\n[Phase 3] Verified Write Address Fault Trap (trap_count=%u).\n", trap_count);
        if (trap_count != 2) {
            printf("FAIL [Phase 3]: Expected trap_count=2, got %u\n", trap_count);
            putchar(TEST_FAILED);
            return 1;
        }
        printf("[Phase 3] Testing ICCM Write Enable Fault Injection (0xE6)...\n");

        putchar(INJECT_ICCM_WREN_FAULT);
        __asm__ volatile ("fence");
        copy_code_to_iccm_dest(ICCM_BASE + 0x300);
        putchar(DISABLE_ICCM_FAULT);
        __asm__ volatile ("fence");

        void (*func_wren_fault)(void) = (void (*)(void))(ICCM_BASE + 0x300);
        printf("[Phase 3] Executing from 0x%x (unwritten due to wren fault, expecting ECC trap)...\n", (uint32_t)(ICCM_BASE + 0x300));
        func_wren_fault();

        printf("FAIL [Phase 3]: Did not hit expected ECC trap on ICCM wren fault!\n");
        putchar(TEST_FAILED);
        return 1;

    } else if (boot_phase == 4) {
        // -------------------------------------------------------------
        // Phase 4: ICCM Access (ME/clken) Fault Injection (0xE7)
        // -------------------------------------------------------------
        printf("\n[Phase 4] Verified Write Enable Fault Trap (trap_count=%u).\n", trap_count);
        if (trap_count != 3) {
            printf("FAIL [Phase 4]: Expected trap_count=3, got %u\n", trap_count);
            putchar(TEST_FAILED);
            return 1;
        }
        printf("[Phase 4] Testing ICCM Access (ME/clken) Fault Injection (0xE7)...\n");

        copy_code_to_iccm_dest(ICCM_BASE + 0x400);

        void (*func_access_fault)(void) = (void (*)(void))(ICCM_BASE + 0x400);
        printf("[Phase 4] Executing from 0x%x with access fault (expecting ECC trap)...\n", (uint32_t)(ICCM_BASE + 0x400));
        putchar(INJECT_ICCM_ACCESS_FAULT);
        __asm__ volatile ("fence");
        func_access_fault();

        putchar(DISABLE_ICCM_FAULT);
        __asm__ volatile ("fence");
        printf("FAIL [Phase 4]: Did not hit expected ECC trap on ICCM access fault!\n");
        putchar(TEST_FAILED);
        return 1;

    } else if (boot_phase == 5) {
        // -------------------------------------------------------------
        // Phase 5: Verification & Completion
        // -------------------------------------------------------------
        printf("\n[Phase 5] Verified Access (ME/clken) Fault Trap (trap_count=%u).\n", trap_count);
        if (trap_count != 4) {
            printf("FAIL [Phase 5]: Expected trap_count=4, got %u\n", trap_count);
            putchar(TEST_FAILED);
            return 1;
        }
        printf("\n=====================================================\n");
        printf(" ALL ICCM Address-XOR Infection Tests PASSED!\n");
        printf(" Total verified ECC fault traps: %u\n", trap_count);
        printf("=====================================================\n");
        putchar(TEST_PASSED);
        return 0;

    } else {
        printf("FAIL: Unexpected boot phase %u\n", boot_phase);
        putchar(TEST_FAILED);
        return 1;
    }
}

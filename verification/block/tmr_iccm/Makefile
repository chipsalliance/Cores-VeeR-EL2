# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Antmicro <www.antmicro.com>

null  :=
space := $(null) #
comma := ,

TEST_DIR := $(abspath $(dir $(lastword $(MAKEFILE_LIST))))
SRCDIR   := $(abspath $(TEST_DIR)../../../../design)
CFGDIR   := $(TEST_DIR)/snapshots/default

TEST_FILES = $(sort $(wildcard test_*.py))

MODULE    ?= $(subst $(space),$(comma),$(subst .py,,$(TEST_FILES)))
TOPLEVEL   = tmr_iccm_wrapper

COMPILE_ARGS = \
 +define+RV_MUBI_WIDTH=2 \
 +define+RV_MUBI_TRUE=2 \
 +define+RV_MUBI_FALSE=1 \
 +define+RV_TRIPLE_MODULAR_REDUNDANCY_ENABLE=1

VERILOG_SOURCES = \
    $(SRCDIR)/lib/el2_assert.sv \
    $(SRCDIR)/el2_mubi_pkg.sv \
    $(SRCDIR)/lib/el2_mem_if.sv \
    $(SRCDIR)/tmr/el2_tmr_voter.sv \
    $(SRCDIR)/tmr/el2_tmr_mubidff.sv \
    $(TEST_DIR)/../tmr_voter/el2_tmr_voter_cov_if.sv \
    $(TEST_DIR)/../tmr_voter/el2_tmr_voter_cov_bind.sv \
    $(SRCDIR)/tmr/el2_tmr_fault_storage.sv \
    $(SRCDIR)/tmr/el2_tmr_iccm.sv \
    $(TEST_DIR)/tmr_iccm_wrapper.sv

include $(TEST_DIR)/../common.mk

export PYTHONPATH := $(PYTHONPATH):$(TEST_DIR)/../tmr_common

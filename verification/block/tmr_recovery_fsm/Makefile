# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Antmicro <www.antmicro.com>

null  :=
space := $(null) #
comma := ,

TEST_DIR := $(abspath $(dir $(lastword $(MAKEFILE_LIST))))
SRCDIR := $(abspath $(TEST_DIR)../../../../design)

TEST_FILES = $(sort $(wildcard test_*.py))

# Halt timeout build configuration (veer.config tmr_halt_timeout_cycles and
# tmr_halt_timeout_action), selected by the test module:
#   test_halt_timeout_fatal - action 0, random cycles
#   test_halt_timeout_reset - action 1, random cycles
#   anything else           - timeout disabled
# Override HALT_TIMEOUT_CYCLES on the command line to reproduce a run.
# Exported so that the tests can read it.

HALT_TIMEOUT_ACTION ?= 0
HALT_TIMEOUT_CYCLES ?= 100
ifeq ($(MODULE),test_halt_timeout_reset)
  HALT_TIMEOUT_ACTION := 1
  HALT_TIMEOUT_CYCLES := 3
endif
ifeq ($(MODULE),test_halt_timeout_disabled)
  HALT_TIMEOUT_CYCLES := 0
endif

ifneq ($(MODULE),)
  ifeq ($(MODULE), $(filter $(MODULE), test_halt_timeout_reset test_halt_timeout_disabled))
    # Separate build per halt timeout configuration
    SIM_BUILD = sim-build$(if $(COVERAGE_TYPE),-$(COVERAGE_TYPE))-tmo$(HALT_TIMEOUT_CYCLES)-$(HALT_TIMEOUT_ACTION)
  endif
endif

MODULE    ?= $(subst $(space),$(comma),$(subst .py,,$(TEST_FILES)))
TOPLEVEL   = el2_tmr_recovery_fsm
EXTRA_ARGS = -I$(SRCDIR)/include/

COMPILE_ARGS = \
 +define+RV_MUBI_WIDTH=2 \
 +define+RV_MUBI_TRUE=2 \
 +define+RV_MUBI_FALSE=1 \
 +define+RV_TRIPLE_MODULAR_REDUNDANCY_ENABLE=1
export HALT_TIMEOUT_CYCLES HALT_TIMEOUT_ACTION

COMPILE_ARGS += \
 +define+RV_TMR_HALT_TIMEOUT_CYCLES=$(HALT_TIMEOUT_CYCLES) \
 +define+RV_TMR_HALT_TIMEOUT_ACTION=$(HALT_TIMEOUT_ACTION)

SIM_BUILD ?= sim-build

VERILOG_SOURCES = \
    $(SRCDIR)/lib/el2_assert.sv \
    $(SRCDIR)/el2_mubi_pkg.sv \
    $(SRCDIR)/tmr/el2_tmr_pkg.sv \
    $(SRCDIR)/tmr/el2_tmr_3way_fatal_check_mubi.sv \
    $(SRCDIR)/tmr/el2_tmr_mubidff.sv \
    $(SRCDIR)/tmr/el2_tmr_recovery_fsm.sv

include $(TEST_DIR)/../common.mk
export PYTHONPATH := $(PYTHONPATH):$(TEST_DIR)/../tmr_common

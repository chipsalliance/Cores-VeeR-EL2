# SPDX-License-Identifier: Apache-2.0
# Copyright 2020 Western Digital Corporation or its affiliates.
# Copyright 2024 Antmicro <www.antmicro.com>
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
# http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
#

ifeq ($(USER_MODE),1)
USER_MODE_OPTS = -set=user_mode=1
else
USER_MODE_OPTS =
endif

CONF_PARAMS ?= -set build_axi4 $(USER_MODE_OPTS)

TEST_CFLAGS = -g -gdwarf -O3 -funroll-all-loops
ABI = -mabi=ilp32
LD_ABI = $(ABI) -march=rv32imac

TB_EXTRA_ARGS ?= +test_halt

DUMP_NAME ?= sim
# can be fst, vcd or saif
TRACE_FORMAT ?= vcd
ifeq ($(TRACE_FORMAT),vcd)
	TRACE_FLAG = --trace
else ifeq ($(TRACE_FORMAT),fst)
	TRACE_FLAG = --trace --trace-fst
else ifeq ($(TRACE_FORMAT),saif)
	TRACE_FLAG = --trace-saif
else
	TRACE_FLAG =
endif

# Check for RV_ROOT
ifeq (,$(wildcard ${RV_ROOT}/configs/veer.config))
$(error env var RV_ROOT does not point to a valid dir! Exiting!)
endif

# Allow snapshot override
target = default
snapshot = $(target)

# Allow tool override
VEER_CONFIG = ${RV_ROOT}/configs/veer.config
IRUN = xrun
VCS = vcs
VLOG = qverilog
VERILATOR = verilator
RIVIERA = riviera
GCC_PREFIX = riscv64-unknown-elf
BUILD_DIR = snapshots/${snapshot}
TBDIR = ${RV_ROOT}/testbench
PICOLIBC_DIR = ${RV_ROOT}/third_party/picolibc/install

GATELEVEL ?= 0
TIMESCALE ?= 1ns/10ps

TMR_TB ?= 0

ifeq ($(TMR_TB),1)
TB_TOP ?= tb_top_tmr
else
TB_TOP ?= tb_top
endif

# Override march depending on used GCC version
ifneq ($(shell which $(GCC_PREFIX)-gcc 2> /dev/null),)
	GCCVERSIONGT11 := $(shell expr `$(GCC_PREFIX)-gcc -dumpversion | cut -f1 -d.` \>= 11)
	ifeq "$(GCCVERSIONGT11)" "1"
		CC_ABI = $(ABI) -march=rv32imc_zicsr_zifencei_zba_zbb_zbc_zbs
	else
		CC_ABI = $(ABI) -march=rv32imc
	endif
endif

# Determine verilator version if possible. Set the flag accordingly. Since
# version v5.006 -Wno-IMPLICIT was renamed to -Wno-IMPLICITSTATIC
VERILATOR_NOIMPLICIT := -Wno-IMPLICITSTATIC
VERILATOR_VERSION    := $(subst .,,$(word 2,$(shell $(VERILATOR) --version 2>/dev/null)))
ifneq ($(VERILATOR_VERSION),)
    ifeq ($(shell test "$(VERILATOR_VERSION)" -lt 5006 2>/dev/null && echo 1),1)
        VERILATOR_NOIMPLICIT := -Wno-IMPLICIT
    endif
endif

ifeq ($(TB_MAX_CYCLES),)
	TB_MAX_CYCLES := ${shell case "$(TEST)" in \
		pmp|pmp_random|dcls_mubi_sweep|csr_access) echo 8000000;; \
		zephyr_*) echo 100000000;; \
		*) echo 2000000;; \
	esac}
endif

VERILATOR_EXTRA_ARGS := -GMAX_CYCLES=$(TB_MAX_CYCLES)
VCS_EXTRA_ARGS := -pvalue+$(TB_TOP).MAX_CYCLES=$(TB_MAX_CYCLES)

VERILATOR_SKIP_WARNINGS = $(VERILATOR_NOIMPLICIT) -Wno-ASCRANGE \
	-Wno-CASEINCOMPLETE -Wno-INITIALDLY -Wno-WIDTH -Wno-UNOPTFLAT -Wno-SIDEEFFECT \
	-Wno-LATCH

ifeq ($(GATELEVEL),1)
	DUT_DEFINE				= +define+GATELEVEL_DUT
	DUT_FILELIST  		= $(TBDIR)/flist_gate
	DUT_NETLIST	 			?=
	ASAP7_CELL_MODELS ?=
	VERILATOR_DEBUG   = $(TRACE_FLAG) --trace-underscore --no-trace-params
	VERILATOR_SKIP_WARNINGS += -Wno-SPECIFYIGN

	TIME_UNIT_PS ?= 10
	CLK_PERIOD_NS ?= 100
	HALF_PERIOD = $(shell awk 'BEGIN { printf "%d", $(CLK_PERIOD_NS) * 1000 / 2 / $(TIME_UNIT_PS) }')
	GATELEVEL_CFLAGS = -DHALF_PERIOD=$(HALF_PERIOD)

	ifeq ($(strip $(DUT_NETLIST)),)
    $(error Set DUT_NETLIST to the netlist output)
  endif
else
	DUT_DEFINE 				=
	DUT_FILELIST 			= $(TBDIR)/flist
	DUT_NETLIST 			=
	ASAP7_CELL_MODELS =
	GATELEVEL_CFLAGS  =
endif

# Define test name
TEST = hello_world
TEST_DIR = ${TBDIR}/asm
HEX_DIR = ${TBDIR}/hex

# Coverage reporting
ifneq ("$(COVERAGE)", "")
    FCOV_DEFINES = +define+FCOV
    VCS_CM_HIER = $(if $(strip $(CM_HIER_FILE)),-cm_hier $(CM_HIER_FILE))
    VCS_CM_HIER_DEP = $(strip $(CM_HIER_FILE))
endif
ifeq ("$(COVERAGE)", "all")
    VERILATOR_COVERAGE = --coverage
    VCS_COVERAGE = -cm line+cond+fsm+tgl+branch+assert
else ifeq ("$(COVERAGE)", "branch")
    VERILATOR_COVERAGE = --coverage-line
    VCS_COVERAGE = -cm branch
else ifeq ("$(COVERAGE)", "toggle")
    VERILATOR_COVERAGE = --coverage-toggle
    VCS_COVERAGE = -cm tgl
else ifeq ("$(COVERAGE)", "functional")
    VERILATOR_COVERAGE = --coverage-user
    VCS_COVERAGE = -cm assert
else ifneq ("$(COVERAGE)", "")
    $(error Unknown COVERAGE value '$(COVERAGE)')
endif

# Determine test directory
ifneq ($(filter zephyr_%,$(TEST)),)
  TEST_DIR = $(RV_ROOT)/tools/zephyr
else ifneq (,$(wildcard $(TBDIR)/tests/$(TEST)))
  TEST_DIR = $(TBDIR)/tests/$(TEST)
endif

OFILES = $(TEST).o

ifdef debug
 DEBUG_PLUS = +dumpon
 IRUN_DEBUG = -access +rc
 IRUN_DEBUG_RUN = -input ${RV_ROOT}/testbench/input.tcl
 VCS_DEBUG = -debug_access+r+w -debug_access+all +memcbk -kdb +define+VCS_DEBUG
 FSDB_DUMP = +fsdb+mda +fsdb+mda_depth=0 +fsdb+struct
 VERILATOR_DEBUG = $(TRACE_FLAG)
 RIVIERA_DEBUG = +access +r
endif

ifdef assert
 ASSERT_DEFINES = +define+RV_ASSERT_ON
endif

# Prevent testbench from returning a non-zero exit code
ifdef tb_silent_fail
 TB_SILENT_FAIL = +define+TB_SILENT_FAIL
endif

# provide specific link file
ifeq (,$(wildcard $(TEST_DIR)/$(TEST).ld))
	LINK = $(BUILD_DIR)/link.ld
else
	LINK = $(TEST_DIR)/$(TEST).ld
endif

VPATH = $(TEST_DIR) $(BUILD_DIR) $(TBDIR)

-include $(TEST_DIR)/$(TEST).mki

# Dhrystone iteration count is configurable only for TEST=dhry.
DHRY_RUNS ?= 1000
ifeq ($(TEST),dhry)
  TEST_CFLAGS += -DDHRY_RUNS=$(DHRY_RUNS)
endif


# Testbench DPI sources
TB_DPI_SRCS = jtagdpi/jtagdpi.c \
              tcp_server/tcp_server.c

TB_DPI_INCS := $(addprefix -I$(TBDIR)/,$(dir $(TB_DPI_SRCS)))
# Simulator host C/C++ flags (keep CFLAGS unmodified so sub-makes are unaffected)
SIM_CFLAGS = $(TB_DPI_INCS) $(CFLAGS)

TB_DPI_SRCS := $(addprefix $(TBDIR)/,$(TB_DPI_SRCS))

# Testbench sources
TB_VERILATOR_SRCS = $(TB_DPI_SRCS)

ifdef TB_ICACHE_FAULT_INJ
TB_ICACHE_FAULT_INJ_FILES = $(TBDIR)/tb_icache_fault_inj.sv
endif
TB_ICACHE_FAULT_INJ_STAMP = .tb_icache_fault_inj_$(if $(TB_ICACHE_FAULT_INJ),1,0)
$(TB_ICACHE_FAULT_INJ_STAMP):
	rm -f .tb_icache_fault_inj_*
	touch $@

TBFILES = $(TBDIR)/tb_top_if.sv \
          $(TBDIR)/tb_top_pkg.sv \
          $(TB_ICACHE_FAULT_INJ_FILES) \
          $(TBDIR)/$(TB_TOP).sv \
          $(TBDIR)/ahb_sif.sv \
          $(TBDIR)/axi_sif.sv \
          $(TBDIR)/jtagdpi/jtagdpi.sv \
          $(TBDIR)/ahb_lite_2to1_mux.sv \
          $(TBDIR)/ahb_lsu_dma_bridge.sv \
          $(TBDIR)/axi4_mux/axi_crossbar_wrap_2x1.v \
          $(TBDIR)/axi4_mux/arbiter.v \
          $(TBDIR)/axi4_mux/axi_crossbar_addr.v \
          $(TBDIR)/axi4_mux/axi_crossbar_rd.v \
          $(TBDIR)/axi4_mux/axi_crossbar.v \
          $(TBDIR)/axi4_mux/axi_crossbar_wr.v \
          $(TBDIR)/axi4_mux/axi_register_rd.v \
          $(TBDIR)/axi4_mux/axi_register_wr.v \
          $(TBDIR)/axi4_mux/priority_encoder.v

defines  = $(BUILD_DIR)/common_defines.vh
defines += ${RV_ROOT}/design/include/el2_def.sv
defines += $(BUILD_DIR)/el2_pdef.vh
defines += +define+TB_TOP=$(TB_TOP)
ifdef TB_ICACHE_FAULT_INJ
defines += +define+TB_ICACHE_FAULT_INJ
endif
includes = -I${BUILD_DIR} -I$(TBDIR)/axi4_mux

CM_HIER_FILE ?= $(BUILD_DIR)/cm.cfg

# Verilator supports only C++14 and newer
VERILATOR_CFLAGS = -std=c++14

# Optimization for better performance; alternative is nothing for
# slower runtime (faster compiles) -O2 for faster runtime (slower
# compiles), or -O for balance.
VERILATOR_MAKE_FLAGS = OPT_FAST="-Os"

# At this point all variables are configured so include the TMR makefile
ifeq ($(TMR_TB),1)
include $(RV_ROOT)/tools/tmr.mk
else
TMR_CONF_PARAMS =
endif

# Targets
all: clean verilator

clean:
	rm -rf *.log *.s *.hex *.dis *.tbl irun* vcs* simv* *.map snapshots $(BUILD_DIR)/cm.cfg* $(BUILD_DIR)/.vcs_cm_libs_* \
	verilator* *.exe obj* *.o *.sym ucli.key vc_hdrs.h csrc *.csv work \
	dataset.asdb library.cfg vsimsa.cfg riviera-build wave.asdb $(ZEPHYR_ELF) .tb_icache_fault_inj_*



############ Model Builds ###############################

# If define files do not exist, then run veer.config.
${BUILD_DIR}/defines.h:
	BUILD_PATH=${BUILD_DIR} ${RV_ROOT}/configs/veer.config -target=$(target) $(CONF_PARAMS) $(TMR_CONF_PARAMS)

${BUILD_DIR}/common_defines.vh: ${BUILD_DIR}/defines.h

VCS_CM_LIBS_ENABLED = $(if $(findstring -cm_libs,$(VCS_COVERAGE) $(VCS_EXTRA_ARGS)),1,0)
VCS_CM_LIBS_STAMP = $(BUILD_DIR)/.vcs_cm_libs_$(VCS_CM_LIBS_ENABLED)
$(VCS_CM_LIBS_STAMP): ${BUILD_DIR}/defines.h
	rm -f $(BUILD_DIR)/.vcs_cm_libs_*
	touch $@

${BUILD_DIR}/cm.cfg: ${BUILD_DIR}/common_defines.vh $(RV_ROOT)/cm.cfg $(VCS_CM_LIBS_STAMP)
	set -e; \
	: > $@.sed; \
	if ! grep -qE '^`define[[:space:]]+RV_LOCKSTEP_ENABLE([[:space:]]|$$)' ${BUILD_DIR}/common_defines.vh; then \
	  echo '/\.lockstep\./d' >> $@.sed; \
	fi; \
	if ! grep -qE '^`define[[:space:]]+RV_LOCKSTEP_REGFILE_ENABLE([[:space:]]|$$)' ${BUILD_DIR}/common_defines.vh; then \
	  echo '/^-node .*(\.regfile\.|\*regfile\*)/d' >> $@.sed; \
	fi; \
	if grep -qE '^`define[[:space:]]+RV_PMP_ENTRIES[[:space:]]+0([[:space:]]|$$)' ${BUILD_DIR}/common_defines.vh; then \
	  echo '/\.pmp\.\*(pmpcfg_ff|csr_wdata)/d' >> $@.sed; \
	elif [ "$(VCS_CM_LIBS_ENABLED)" = "0" ]; then \
	  echo '/\.pmp\.\*pmpcfg_ff/d' >> $@.sed; \
	fi; \
	sed -E -f $@.sed $(RV_ROOT)/cm.cfg > $@.tmp; \
	rm -f $@.sed; \
	mv -f $@.tmp $@

ifeq ($(TMR_TB),0)
verilator-build: ${TBFILES} ${BUILD_DIR}/defines.h $(TB_VERILATOR_SRCS) $(TB_ICACHE_FAULT_INJ_STAMP)
	$(VERILATOR) --binary --build --cc -CFLAGS "${SIM_CFLAGS} ${VERILATOR_CFLAGS} ${GATELEVEL_CFLAGS}" --coverage-max-width 20000 $(defines) $(FCOV_DEFINES) \
	  $(includes) -I${RV_ROOT}/testbench -f $(DUT_FILELIST) $(DUT_DEFINE) $(DUT_NETLIST) $(ASAP7_CELL_MODELS) --timescale $(TIMESCALE) \
	  $(VERILATOR_SKIP_WARNINGS) $(VERILATOR_EXTRA_ARGS) ${TB_SILENT_FAIL} ${TBFILES} --top-module $(TB_TOP) \
	  $(TB_VERILATOR_SRCS) --autoflush --timing --assert $(VERILATOR_DEBUG) $(VERILATOR_COVERAGE) -fno-table
	touch verilator-build
endif

vcs-build: ${TBFILES} ${BUILD_DIR}/defines.h $(TB_ICACHE_FAULT_INJ_STAMP) $(VCS_CM_HIER_DEP)
	env -u MAKEFLAGS -u MFLAGS $(VCS) $(VCS_DEBUG) $(VCS_EXTRA_ARGS) -full64 -assert svaext -sverilog $(FCOV_DEFINES) +define+RV_OPENSOURCE $(ASSERT_DEFINES) \
	  +error+500 +incdir+${RV_ROOT}/design/lib \
	  +incdir+${RV_ROOT}/design/include ${BUILD_DIR}/common_defines.vh \
	  +incdir+$(BUILD_DIR)  +libext+.v $(defines) -CFLAGS "${SIM_CFLAGS}" \
	  $(VCS_CM_HIER) $(VCS_COVERAGE) -timescale=$(TIMESCALE) \
	  -f ${RV_ROOT}/testbench/flist -top $(TB_TOP) ${TBFILES} ${TB_DPI_SRCS} -l vcs.log
	touch vcs-build

irun-build: ${TBFILES} ${BUILD_DIR}/defines.h $(TB_ICACHE_FAULT_INJ_STAMP)
	$(IRUN) -64bit -elaborate $(IRUN_DEBUG) $(ASSERT_DEFINES) -q -sv -sysv -nowarn CUVIHR \
	  -xmlibdirpath . -xmlibdirname veer.build \
	  -incdir ${RV_ROOT}/design/lib -incdir ${RV_ROOT}/design/include \
	  -vlog_ext +.vh+.h $(defines) -incdir $(BUILD_DIR) \
	  -f ${RV_ROOT}/testbench/flist -top $(TB_TOP)  ${TBFILES} \
	  -I${RV_ROOT}/testbench -elaborate  -snapshot ${snapshot} $(profile)
	touch irun-build

riviera-build: ${TBFILES} ${BUILD_DIR}/defines.h $(TB_ICACHE_FAULT_INJ_STAMP)
	vlib work
	vlog -work work ${ASSERT_DEFINES} \
		+incdir+${RV_ROOT}/design/lib \
		+incdir+${RV_ROOT}/design/include \
		+incdir+${BUILD_DIR} \
		-y ${RV_ROOT}/design/lib +libext+.v+.vh \
		$(defines) \
		-f ${RV_ROOT}/testbench/flist \
		${TBFILES}
	touch riviera-build

############ TEST Simulation ###############################

ifeq ($(TMR_TB),0)
verilator: program.hex verilator-build
	# Only C/asm tests produce $(TEST).sym (not Zephyr or canned hex), and
	# tb_top stops if +symbols names a missing file, so pass it only if present.
	./obj_dir/Vtb_top ${TB_EXTRA_ARGS} \
		+program_hex=program.hex $$(test -f $(TEST).sym && echo +symbols=$(TEST).sym) \
		+trace=$(DUMP_NAME).$(TRACE_FORMAT)
endif

irun: program.hex irun-build
	$(IRUN) -64bit -abvglobalfailurelimit 1 +lic_queue -licqueue \
	  -status -xmlibdirpath . -xmlibdirname veer.build \
	  -snapshot ${snapshot} -r $(snapshot) $(IRUN_DEBUG_RUN) $(profile)

vcs: program.hex vcs-build
	./simv $(DEBUG_PLUS) $(FSDB_DUMP) +vcs+lic+wait -a vcs.log

vlog: program.hex ${TBFILES} ${BUILD_DIR}/defines.h
	$(VLOG) -l vlog.log -sv -mfcu +incdir+${BUILD_DIR}+${RV_ROOT}/design/include+${RV_ROOT}/design/lib -ccflags "${SIM_CFLAGS}"\
        $(ASSERT_DEFINES) $(defines) -f ${RV_ROOT}/testbench/flist ${TBFILES} ${TB_DPI_SRCS} -R +nowarn3829 +nowarn2583 ${DEBUG_PLUS} -suppress 14408 -suppress 16154

riviera: program.hex riviera-build
	vsim -c -lib work ${DEBUG_PLUS} ${RIVIERA_DEBUG} $(TB_TOP) -do "run -all; exit" -l riviera.log



############ TEST build ###############################

picolibc:
	$(MAKE) -f ${RV_ROOT}/tools/picolibc.mk all

ifeq ($(shell which $(GCC_PREFIX)-gcc 2> /dev/null),)
program.hex: ${BUILD_DIR}/defines.h
	@echo " !!! No $(GCC_PREFIX)-gcc in path, using canned hex files !!"
	$(eval USER_MODE := $(if $(shell grep "define \+RV_USER_MODE \+1" ${BUILD_DIR}/defines.h),1,0))
	stat ${HEX_DIR}/user_mode${USER_MODE}/$(TEST).hex >/dev/null 2>&1; \
	if [ $$? -eq 0 ]; then \
		cp ${HEX_DIR}/user_mode${USER_MODE}/$(TEST).hex program.hex; \
	else \
		echo "Canned hex not found: ${HEX_DIR}/user_mode${USER_MODE}/$(TEST).hex"; \
		exit 1; \
	fi
else ifneq (,$(wildcard $(TEST_DIR)/$(TEST).makefile))
program.hex: picolibc
	@echo Building $(TEST) via $(TEST_DIR)/$(TEST).makefile
	$(MAKE) -f $(TEST_DIR)/$(TEST).makefile
else ifneq ($(filter zephyr_%,$(TEST)),)
TEST_NAME := $(patsubst zephyr_%,%,$(TEST))
ZEPHYR_ELF := $(RV_ROOT)/tools/zephyr/build/zephyr/zephyr.elf

$(ZEPHYR_ELF):
	cd $(RV_ROOT)/tools/zephyr && west build -p always -b veer_el2_tb $(ZEPHYR_BASE)/samples/$(TEST_NAME) -- -DEXTRA_ZEPHYR_MODULES=$(RV_ROOT)/tools $(ZEPHYR_CONFIG)

program.hex: $(ZEPHYR_ELF)
	$(GCC_PREFIX)-objcopy -O verilog $(ZEPHYR_ELF) program.hex
else
program.hex: picolibc $(OFILES) ${BUILD_DIR}/defines.h
	@echo Building $(TEST)
	$(GCC_PREFIX)-gcc $(LD_ABI) --verbose -Wl,-Map=$(TEST).map -T$(LINK) --specs=$(PICOLIBC_DIR)/picolibc.specs $(TEST_LIBS) -nostartfiles $(OFILES) -o $(TEST).exe
	$(GCC_PREFIX)-objcopy -O verilog  $(TEST).exe program.hex
	$(GCC_PREFIX)-objdump -S  $(TEST).exe > $(TEST).dis
	$(GCC_PREFIX)-nm -B -n $(TEST).exe > $(TEST).sym
	@echo Completed building $(TEST)


%.o : %.s ${BUILD_DIR}/defines.h
	$(GCC_PREFIX)-cpp -I${BUILD_DIR}  $<  > $*.cpp.s
	$(GCC_PREFIX)-as ${CC_ABI} $*.cpp.s -o $@


%.o : %.c picolibc ${BUILD_DIR}/defines.h
	$(GCC_PREFIX)-gcc ${includes} --specs=$(PICOLIBC_DIR)/picolibc.specs ${TEST_CFLAGS} -DCOMPILER_FLAGS="\"${TEST_CFLAGS}\"" ${CC_ABI} -c $< -o $@

endif


help:
	@echo Make sure the environment variable RV_ROOT is set.
	@echo Possible targets: verilator vcs irun vlog riviera help clean all verilator-build irun-build vcs-build riviera-build program.hex

.PHONY: help clean picolibc verilator vcs irun vlog riviera

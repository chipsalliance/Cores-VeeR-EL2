# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Antmicro <www.antmicro.com>

"""Generated VeeR EL2 configuration files."""

# Generated files compiled before the VeeR RTL.
EL2_CONFIG_SRCS = [
    "common_defines.vh",
]

# Generated files made available as include files.
EL2_CONFIG_HDRS = [
    "el2_pdef.vh",
    "el2_param.vh",
    "pd_defines.vh",
    "pic_map_auto.svh",
]

# All generated files renamed by prefix_macros.sh.
EL2_CONFIG_FILES = EL2_CONFIG_SRCS + EL2_CONFIG_HDRS

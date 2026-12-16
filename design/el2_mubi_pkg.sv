// SPDX-License-Identifier: Apache-2.0
// Copyright 2025-2026 Antmicro <www.antmicro.com>
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
// http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
//
// Implementation derived from https://github.com/lowRISC/opentitan/blob/891c6079b2f19650f2bb6d248c28ea4cfbd746d2/hw/ip/prim/rtl/prim_mubi_pkg.sv#L31

`include "common_defines.vh"
// Only needed when el2_assert.sv was not compiled before this file (Bazel).
// Other flows compile it first and may not have design/lib on the include path.
`ifndef ASSERT_STATIC_IN_PACKAGE
`include "el2_assert.sv"
`endif

package el2_mubi_pkg;

  // Multibit feature without DCLS feature enabled
  // doesn't apply any encoding to the logic
`ifdef RV_LOCKSTEP_ENABLE
  parameter int El2MuBiWidth = `RV_MUBI_WIDTH;
`elsif RV_TRIPLE_MODULAR_REDUNDANCY_ENABLE
  parameter int El2MuBiWidth = `RV_MUBI_WIDTH;
`else
  parameter int El2MuBiWidth = 1;
`endif

  typedef logic [El2MuBiWidth-1:0] el2_mubi_t;

`ifdef RV_LOCKSTEP_ENABLE
  parameter el2_mubi_t El2MuBiTrue = `RV_MUBI_TRUE;
  parameter el2_mubi_t El2MuBiFalse = `RV_MUBI_FALSE;
`elsif RV_TRIPLE_MODULAR_REDUNDANCY_ENABLE
  parameter el2_mubi_t El2MuBiTrue = `RV_MUBI_TRUE;
  parameter el2_mubi_t El2MuBiFalse = `RV_MUBI_FALSE;
`else
  parameter el2_mubi_t El2MuBiTrue = 1'b1;
  parameter el2_mubi_t El2MuBiFalse = 1'b0;
`endif

  // This is a prerequisite for the multibit functions below to work
  `ASSERT_STATIC_IN_PACKAGE(CheckMuBiValsComplementary, El2MuBiTrue == ~El2MuBiFalse)

  function automatic el2_mubi_t mubi_check_invalid(el2_mubi_t val);
    return (val inside {El2MuBiTrue, El2MuBiFalse}) ? El2MuBiFalse : El2MuBiTrue;
  endfunction : mubi_check_invalid

  function automatic logic mubi_check_true(el2_mubi_t val);
    return val == El2MuBiTrue;
  endfunction : mubi_check_true

  function automatic logic mubi_check_false(el2_mubi_t val);
    return val == El2MuBiFalse;
  endfunction : mubi_check_false

  function automatic el2_mubi_t mubi_from_bool(logic val);
    return val == 0 ? El2MuBiFalse : El2MuBiTrue;
  endfunction : mubi_from_bool

  // Performs a logical NOT of a single multibit value.
  function automatic el2_mubi_t mubi_not(el2_mubi_t a);
    if (mubi_check_true(a)) begin
      return El2MuBiFalse;
    end else if (mubi_check_false(a)) begin
      return El2MuBiTrue;
    end else begin
      return a; // Invalid so can't perform the operation. Pass it through
    end
  endfunction : mubi_not

  // Performs a logical OR operation between two multibit values.
  function automatic el2_mubi_t mubi_or(el2_mubi_t a, el2_mubi_t b);
    logic [El2MuBiWidth-1:0] a_in, b_in, out;
    a_in = a;
    b_in = b;
    for (int k = 0; k < El2MuBiWidth; k++) begin
      out[k] = El2MuBiTrue[k] ? a_in[k] || b_in[k] : a_in[k] && b_in[k];
    end
    return el2_mubi_t'(out);
  endfunction : mubi_or

  function automatic el2_mubi_t mubi_invalid_to_true(el2_mubi_t val);
    return mubi_or(val, mubi_check_invalid(val));
  endfunction : mubi_invalid_to_true

  // Performs a logical OR operation between three multibit values.
  function automatic el2_mubi_t mubi_or3(el2_mubi_t a, el2_mubi_t b, el2_mubi_t c);
    logic [El2MuBiWidth-1:0] a_in, b_in, c_in,out;
    a_in = a;
    b_in = b;
    c_in = c;
    for (int k = 0; k < El2MuBiWidth; k++) begin
      out[k] = El2MuBiTrue[k] ? a_in[k] || b_in[k] || c_in[k] : a_in[k] && b_in[k] && c_in[k];
    end
    return el2_mubi_t'(out);
  endfunction : mubi_or3

  // Performs a logical AND operation between two multibit values.
  function automatic el2_mubi_t mubi_and(el2_mubi_t a, el2_mubi_t b);
    logic [El2MuBiWidth-1:0] a_in, b_in, out;
    a_in = a;
    b_in = b;
    for (int k = 0; k < El2MuBiWidth; k++) begin
      out[k] = El2MuBiTrue[k] ? a_in[k] && b_in[k] : a_in[k] || b_in[k];
    end
    return el2_mubi_t'(out);
  endfunction : mubi_and

  // Performs a logical AND operation between three multibit values.
  function automatic el2_mubi_t mubi_and3(el2_mubi_t a, el2_mubi_t b, el2_mubi_t c);
    logic [El2MuBiWidth-1:0] a_in, b_in, c_in, out;
    a_in = a;
    b_in = b;
    c_in = c;
    for (int k = 0; k < El2MuBiWidth; k++) begin
      out[k] = El2MuBiTrue[k] ? a_in[k] && b_in[k] && c_in[k] : a_in[k] || b_in[k] || c_in[k];
    end
    return el2_mubi_t'(out);
  endfunction : mubi_and3

  function automatic el2_mubi_t el2_mubi_mux_el2_mubi_true (
      el2_mubi_t sel, el2_mubi_t match, el2_mubi_t mismatch
    );
    el2_mubi_t steps [El2MuBiWidth];
    steps[0] = El2MuBiTrue[0] == sel[0] ? match : mismatch;
    for (int i=1; i < El2MuBiWidth; ++i) begin
      steps[i] = El2MuBiTrue[i] == sel[i] ? steps[i-1] : mismatch;
    end
    return steps[El2MuBiWidth-1];
  endfunction : el2_mubi_mux_el2_mubi_true

endpackage

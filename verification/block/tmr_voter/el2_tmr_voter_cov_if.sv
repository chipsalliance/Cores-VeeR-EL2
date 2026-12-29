// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Antmicro <www.antmicro.com>
//
// Functional coverage for the TMR majority voter (el2_tmr_voter).

`ifdef FCOV
`include "common_defines.vh"
`ifdef RV_TRIPLE_MODULAR_REDUNDANCY_ENABLE

interface el2_tmr_voter_cov_if
  import el2_mubi_pkg::*;
#(
  parameter unsigned Width = 1
) (
    // inputs
    input logic [Width-1:0] cov_in_a,
    input logic [Width-1:0] cov_in_b,
    input logic [Width-1:0] cov_in_c,
    input el2_mubi_t        cov_en_a,
    input el2_mubi_t        cov_en_b,
    input el2_mubi_t        cov_en_c,
    // outputs
    input logic [Width-1:0] cov_out,
    input el2_mubi_t        cov_fault_a,
    input el2_mubi_t        cov_fault_b,
    input el2_mubi_t        cov_fault_c,
    input el2_mubi_t        cov_critical
);

  // All three cores must be enabled to sample coverage
  logic all_en, any_fault;
  assign all_en = mubi_check_true(cov_en_a) &&
                  mubi_check_true(cov_en_b) &&
                  mubi_check_true(cov_en_c);
  assign any_fault = (mubi_check_true(cov_fault_a) || mubi_check_true(cov_fault_b) || mubi_check_true(cov_fault_c));


  // All inputs agree -> no fault is flagged.
  covergroup voter_agree_cg @(cov_in_a or cov_in_b or cov_in_c or
                              cov_en_a or cov_en_b or cov_en_c);
    all_agree_cp: coverpoint (cov_in_a == cov_in_b) && (cov_in_b == cov_in_c) && (cov_out == cov_in_a) && (cov_out == cov_in_b) && (cov_out == cov_in_c) && mubi_check_false(cov_fault_a)  && mubi_check_false(cov_fault_b) && mubi_check_false(cov_fault_c) && mubi_check_false(cov_critical) iff (all_en);
  endgroup

  // One input off -> voter flags exactly that core
  covergroup voter_single_fault_cg @(cov_in_a or cov_in_b or cov_in_c or
                                     cov_en_a or cov_en_b or cov_en_c);
    // Fault detected on inputs a, b, c
    fault_a_cp: coverpoint (cov_in_a != cov_in_b) && (cov_in_b == cov_in_c) && (cov_out == cov_in_b) && (cov_out == cov_in_c) && mubi_check_true(cov_fault_a)  && mubi_check_false(cov_fault_b) && mubi_check_false(cov_fault_c) && mubi_check_false(cov_critical) iff (all_en);
    fault_b_cp: coverpoint (cov_in_b != cov_in_c) && (cov_in_a == cov_in_c) && (cov_out == cov_in_a) && (cov_out == cov_in_c) && mubi_check_false(cov_fault_a) && mubi_check_true(cov_fault_b)  && mubi_check_false(cov_fault_c) && mubi_check_false(cov_critical) iff (all_en);
    fault_c_cp: coverpoint (cov_in_c != cov_in_a) && (cov_in_a == cov_in_b) && (cov_out == cov_in_a) && (cov_out == cov_in_b) && mubi_check_false(cov_fault_a) && mubi_check_false(cov_fault_b) && mubi_check_true(cov_fault_c)  && mubi_check_false(cov_critical) iff (all_en);

    // Fault detected on the least significant bit of the input
    fault_lsb_cp: coverpoint any_fault && ((cov_in_a[0] != cov_out[0]) || (cov_in_b[0] != cov_out[0]) || (cov_in_c[0] != cov_out[0])) iff (all_en);
    // Fault detected on the most significant bit of the input
    fault_msb_cp: coverpoint any_fault && ((cov_in_a[Width-1] != cov_out[Width-1]) || (cov_in_b[Width-1] != cov_out[Width-1]) || (cov_in_c[Width-1] != cov_out[Width-1])) iff (all_en);
  endgroup

  // Disabled-core scenarios
  covergroup voter_disabled_cg @(cov_in_a or cov_in_b or cov_in_c or
                                 cov_en_a or cov_en_b or cov_en_c);
    // All inputs were enabled/disabled during fault detection
    all_en_fault_cp: coverpoint all_en iff (any_fault);

    // Input A was enabled/disabled during fault detection on A
    a_en_fault_cp: coverpoint mubi_check_true(cov_en_a) iff (mubi_check_true(cov_fault_a));
    // Input B was enabled/disabled during fault detection on B
    b_en_fault_cp: coverpoint mubi_check_true(cov_en_b) iff (mubi_check_true(cov_fault_b));
    // Input C was enabled/disabled during fault detection on C
    c_en_fault_cp: coverpoint mubi_check_true(cov_en_c) iff (mubi_check_true(cov_fault_c));

    // Input A was disabled during fault detection on B or C
    a_dis_fault_cp: coverpoint mubi_check_true(cov_fault_b) || mubi_check_true(cov_fault_c) iff (mubi_check_false(cov_en_a));
    // Input B was disabled during fault detection on A or C
    b_dis_fault_cp: coverpoint mubi_check_true(cov_fault_a) || mubi_check_true(cov_fault_c) iff (mubi_check_false(cov_en_b));
    // Input C was disabled during fault detection on A or B
    c_dis_fault_cp: coverpoint mubi_check_true(cov_fault_a) || mubi_check_true(cov_fault_b) iff (mubi_check_false(cov_en_c));

    // Inputs A and B were disabled during fault detection on C
    ab_dis_fault_cp: coverpoint mubi_check_true(cov_fault_c) iff (mubi_check_false(cov_en_a) && mubi_check_false(cov_en_b));
    // Inputs A and C were disabled during fault detection on B
    ac_dis_fault_cp: coverpoint mubi_check_true(cov_fault_b) iff (mubi_check_false(cov_en_a) && mubi_check_false(cov_en_c));
    // Inputs B and C were disabled during fault detection on A
    bc_dis_fault_cp: coverpoint mubi_check_true(cov_fault_a) iff (mubi_check_false(cov_en_b) && mubi_check_false(cov_en_c));
  endgroup

  // Critical fault
  covergroup voter_critical_cg @(cov_in_a or cov_in_b or cov_in_c or
                                 cov_en_a or cov_en_b or cov_en_c);
    critical_fault_cp: coverpoint (cov_in_a != cov_in_b) && (cov_in_a != cov_in_c) && (cov_in_b != cov_in_c) && mubi_check_true(cov_critical) iff (all_en);
    critical_partial_en_cp: coverpoint any_fault && mubi_check_true(cov_critical) iff (!all_en);
  endgroup

  voter_agree_cg        voter_agree_cg_inst;
  voter_single_fault_cg voter_single_fault_cg_inst;
  voter_disabled_cg     voter_disabled_cg_inst;
  voter_critical_cg     voter_critical_cg_inst;

  initial begin
    voter_agree_cg_inst        = new();
    voter_single_fault_cg_inst = new();
    voter_disabled_cg_inst     = new();
    voter_critical_cg_inst     = new();
  end

endinterface

`endif  // RV_TRIPLE_MODULAR_REDUNDANCY_ENABLE
`endif  // FCOV

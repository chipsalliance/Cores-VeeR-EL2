// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Antmicro <www.antmicro.com>

/*
  This module implements a fault state storage element. Internally, there are
  3 FFs which output is majority voted. The output is connected back to their
  inputs creating a self-correcting TMR storage. To control what's stored each
  FF input is ANDed with the clear signal and ORed with external fault
  detection signal. All signals use multi-bit logic. Invalid values are
  treated as faults.
*/
`ifdef RV_TRIPLE_MODULAR_REDUNDANCY_ENABLE
module el2_tmr_fault_storage (
  input  logic  clk,
  input  logic  rst_l,

  input  el2_mubi_pkg::el2_mubi_t fault_i,  // Fault detection input
  output el2_mubi_pkg::el2_mubi_t fault_o,  // Fault state output
  input  el2_mubi_pkg::el2_mubi_t clr_i     // Fault clear input
);
  import el2_mubi_pkg::*;

  el2_mubi_pkg::el2_mubi_t fault_o_not_false, fault_i_not_false;
  assign fault_o_not_false = mubi_from_bool(!mubi_check_false(fault_o));
  assign fault_i_not_false = mubi_from_bool(!mubi_check_false(fault_i));

  el2_mubi_pkg::el2_mubi_t fault_set;
  assign fault_set = mubi_or(mubi_or(fault_o, fault_i), mubi_or(fault_o_not_false, fault_i_not_false));

  // Storage elements
  el2_mubi_pkg::el2_mubi_t fault[3];
  for (genvar i=0; i<3; i++) begin : storage
      el2_tmr_mubidff dff (.*, .din(mubi_and(mubi_not(clr_i), fault_set)), .dout(fault[i]));
  end

  // Majority voting
  rvtmr #(.WIDTH($bits(el2_mubi_t))) voter (.I(fault), .O(fault_o));

endmodule
`endif

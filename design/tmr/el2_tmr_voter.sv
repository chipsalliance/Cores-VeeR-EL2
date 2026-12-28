// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Antmicro <www.antmicro.com>

`ifdef RV_TRIPLE_MODULAR_REDUNDANCY_ENABLE

module el2_tmr_voter # (
  parameter unsigned Width = 1  // Signal width
) (
  // Inputs to the voter
  input  logic [Width-1:0] in_a,
  input  logic [Width-1:0] in_b,
  input  logic [Width-1:0] in_c,

  // Input enable
  input  el2_mubi_pkg::el2_mubi_t en_a,
  input  el2_mubi_pkg::el2_mubi_t en_b,
  input  el2_mubi_pkg::el2_mubi_t en_c,

  // Majority voter output
  output logic [Width-1:0] out,

  // Fault indicators
  output el2_mubi_pkg::el2_mubi_t fault_a,
  output el2_mubi_pkg::el2_mubi_t fault_b,
  output el2_mubi_pkg::el2_mubi_t fault_c,

  // Critical (unrecoverable) fault inidicator
  output el2_mubi_pkg::el2_mubi_t critical

);
  import el2_mubi_pkg::*;

  logic [Width-1:0] in[3];
  el2_mubi_t        en[3];

  // Mux data inputs
  assign in[0] = mubi_check_true(en_a) ? in_a : in_b;
  assign in[1] = mubi_check_true(en_b) ? in_b : in_c;
  assign in[2] = mubi_check_true(en_c) ? in_c : in_a;

  // Enable inputs aren't muxed
  assign en = '{en_a, en_b, en_c};

  // Majority voting
  rvtmr #(.WIDTH(Width)) voter (
    .I (in),
    .O (out)
  );

  // Fault detection
  el2_mubi_t fault[3];
  for (genvar i=0; i<3; ++i) begin : fault_detection

    // Compare bit-by-bit and OR reduce
    el2_mubi_t neq_any;
    always_comb begin
      neq_any = El2MuBiFalse;
      for (int j=0; j<Width; ++j) begin
        neq_any = mubi_or(neq_any, mubi_from_bool(in[i][j] ^ out[j]));
      end
    end

    // Gate with enable
    assign fault[i] = mubi_and(neq_any, en[i]);
  end

  // Critical output. With fewer than 3 inputs enabled any fault is critical
  // as the correct state can't be determined.
  el2_mubi_t fault_maj;
  rvtmr #(.WIDTH($bits(el2_mubi_t))) fault_maj_tmr (
    .I (fault),
    .O (fault_maj)
  );

  // Map outputs
  assign fault_a = mubi_or(fault[0], fault_maj);
  assign fault_b = mubi_or(fault[1], fault_maj);
  assign fault_c = mubi_or(fault[2], fault_maj);

  assign critical = mubi_or(fault_maj, mubi_and(mubi_or3(fault[0], fault[1], fault[2]),
                                                mubi_not(mubi_and3(en_a, en_b, en_c))));

`ifdef FCOV
  el2_tmr_voter_cov_bind el2_tmr_voter_cov_bind();
`endif

endmodule

`endif

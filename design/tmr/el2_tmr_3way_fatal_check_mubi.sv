// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Antmicro <www.antmicro.com>

// Compare 2 out of 3 inputs 'in' based on the 'faulty_core' value.
// Sets 'fatal' to El2MuBiTrue when at least one of the inputs is marked as
// faulty and remaining 2 differ.
// If all `faulty_core` values are El2MuBiFalse, compare
// all 3 inputs 'in' and set 'fatal' when all differ from each other (no 2-of-3 majority)

`ifdef RV_TRIPLE_MODULAR_REDUNDANCY_ENABLE

module el2_tmr_3way_fatal_check_mubi
#(
  parameter unsigned Width=1
)
(
  input  logic [Width-1:0] in[3],
  input  el2_mubi_pkg::el2_mubi_t faulty_core[3],
  output el2_mubi_pkg::el2_mubi_t fatal
);

  logic cmp_t[3], cmp_c[3];
  assign cmp_t[0] = in[0] == in[1] & el2_mubi_pkg::mubi_check_true(faulty_core[2]);
  assign cmp_t[1] = in[1] == in[2] & el2_mubi_pkg::mubi_check_true(faulty_core[0]);
  assign cmp_t[2] = in[0] == in[2] & el2_mubi_pkg::mubi_check_true(faulty_core[1]);
  assign cmp_c[0] = in[0] != in[1] | el2_mubi_pkg::mubi_check_false(faulty_core[2]);
  assign cmp_c[1] = in[1] != in[2] | el2_mubi_pkg::mubi_check_false(faulty_core[0]);
  assign cmp_c[2] = in[0] != in[2] | el2_mubi_pkg::mubi_check_false(faulty_core[1]);

  el2_mubi_pkg::el2_mubi_t internal[3];
  for (genvar j=0; j < 3; ++j) begin : internal_mubi
    for (genvar i=0; i < el2_mubi_pkg::El2MuBiWidth; ++i) begin : per_bit_voter
      if (el2_mubi_pkg::El2MuBiFalse[i])
        assign internal[j][i] = cmp_t[j];
      else
        assign internal[j][i] = cmp_c[j];
    end
  end

  // No 2-of-3 majority: all inputs pairwise different.
  // Both polarities are computed separately and spread over complementary
  // MuBi bits, so a single upset yields an invalid encoding.
  logic maj_t, maj_c;
  assign maj_t = (in[0] == in[1]) | (in[1] == in[2]) | (in[0] == in[2]);
  assign maj_c = (in[0] != in[1]) & (in[1] != in[2]) & (in[0] != in[2]);

  el2_mubi_pkg::el2_mubi_t no_majority;
  for (genvar i=0; i < el2_mubi_pkg::El2MuBiWidth; ++i) begin : no_majority_mubi
    if (el2_mubi_pkg::El2MuBiFalse[i])
      assign no_majority[i] = maj_t;
    else
      assign no_majority[i] = maj_c;
  end

  assign fatal = el2_mubi_pkg::mubi_or(no_majority, el2_mubi_pkg::mubi_and(
      el2_mubi_pkg::mubi_and3(internal[0], internal[1], internal[2]),
      el2_mubi_pkg::mubi_or3(faulty_core[0], faulty_core[1], faulty_core[2])
    )
  );

`ifdef RV_ASSERT_ON
  // No core flagged as faulty and all inputs pairwise different -> no 2-of-3
  // majority exists, so 'fatal' must be El2MuBiTrue.
  assert_fatal_on_no_majority: assert #0 (
    !(el2_mubi_pkg::mubi_check_false(faulty_core[0]) &
      el2_mubi_pkg::mubi_check_false(faulty_core[1]) &
      el2_mubi_pkg::mubi_check_false(faulty_core[2]) &
      (in[0] != in[1]) & (in[1] != in[2]) & (in[0] != in[2]))
    | el2_mubi_pkg::mubi_check_true(fatal)
  ) else $error("fatal not El2MuBiTrue: all inputs differ, no core flagged as faulty");
`endif
endmodule

`endif

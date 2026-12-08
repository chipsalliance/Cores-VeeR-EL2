// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Antmicro <www.antmicro.com>
//
// Binds the TMR-voter functional coverage interface to el2_tmr_voter
// Instantiated inside the voter (also FCOV-guarded)

`ifdef RV_TRIPLE_MODULAR_REDUNDANCY_ENABLE
`ifdef FCOV

module el2_tmr_voter_cov_bind ();
  bind el2_tmr_voter el2_tmr_voter_cov_if #(
    .Width(Width)
  ) el2_tmr_voter_cov (
    .cov_in_a    (in_a),
    .cov_in_b    (in_b),
    .cov_in_c    (in_c),
    .cov_en_a    (en_a),
    .cov_en_b    (en_b),
    .cov_en_c    (en_c),
    .cov_out     (out),
    .cov_fault_a (fault_a),
    .cov_fault_b (fault_b),
    .cov_fault_c (fault_c),
    .cov_critical(critical)
  );
endmodule

`endif
`endif

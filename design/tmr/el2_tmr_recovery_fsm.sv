// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Antmicro <www.antmicro.com>

`ifdef RV_TRIPLE_MODULAR_REDUNDANCY_ENABLE

module el2_tmr_recovery_fsm
  import el2_mubi_pkg::*;
  import el2_tmr_pkg::*;
(
    input  logic clk,
    input  logic rst_l,
    input  el2_mubi_t   external_flag,
    input  el2_mubi_t   dma_pending,
    output el2_mubi_t   clear_external_flag,

    input  el2_mubi_t   faulty_core[3],

    output el2_mubi_t   recovery_gpr_en_veer[3],
    output logic        recovery_gpr_wen_veer[3],
    output logic [ 4:0] recovery_gpr_wraddr_veer[3],
    output logic [31:0] recovery_gpr_wrdata_veer[3],
    output logic [ 4:0] recovery_gpr_rdaddr_veer[3],
    input  logic [31:0] recovery_gpr_rddata_veer[3],

    output el2_mubi_t   recovery_csr_en_veer[3],
    output logic        recovery_csr_wen_veer[3],
    output logic [11:0] recovery_csr_wraddr_veer[3],
    output logic [31:0] recovery_csr_wrdata_veer[3],
    output logic [11:0] recovery_csr_rdaddr_veer[3],
    input  logic [31:0] recovery_csr_rddata_veer[3],

    input  logic [31:0] recovery_pause_rddata_veer[3],
    input  logic        recovery_pause_state_rddata_veer[3],
    output logic        recovery_pause_write_veer[3],
    output logic [31:0] recovery_pause_wrdata_veer[3],
    output logic        recovery_pause_state_wrdata_veer[3],

    input  logic        recovery_priv_mode_rddata_veer[3],
    output logic        recovery_priv_mode_write_veer[3],
    output logic        recovery_priv_mode_wrdata_veer[3],

    // VeeR reset control
    output logic      sync_rst_l,
    output el2_mubi_t gate_outputs,

    // VeeR reset vector and PC
    input  logic [31:1] rst_vec,
    output logic [31:1] rst_vec_veer[3],
    input  logic [31:1] dec_tlu_npc_veer[3],

    // VeeR exec ctrl
    output logic mpc_debug_halt_req_veer[3],
    input  logic mpc_debug_halt_ack_veer[3],
    output logic mpc_debug_run_req_veer[3],
    input  logic mpc_debug_run_ack_veer[3],
    output logic mpc_reset_run_req_veer[3],

    // External exec ctrl
    input  logic ext_mpc_debug_halt_req_veer[3],
    output logic ext_mpc_debug_halt_ack_veer[3],
    input  logic ext_mpc_debug_run_req_veer[3],
    output logic ext_mpc_debug_run_ack_veer[3],
    input  logic ext_mpc_reset_run_req_veer[3],

    // Status flags
    output el2_mubi_t pending,
    output el2_mubi_t fatal_err,

    input  logic scan_mode
);
  // Halt timeout: number of cycles the recovery waits in HALT_CORES for the
  // halt acknowledge of the non-faulty cores. 0 disables the timeout.
`ifdef RV_TMR_HALT_TIMEOUT_CYCLES
  localparam int unsigned HaltTimeoutCycles = `RV_TMR_HALT_TIMEOUT_CYCLES;
`else
  localparam int unsigned HaltTimeoutCycles = 0;
`endif
  // Action on halt timeout: 0 - report a fatal error,
  //                         1 - reset all cores without recovery
`ifdef RV_TMR_HALT_TIMEOUT_ACTION
  localparam bit HaltTimeoutAction = `RV_TMR_HALT_TIMEOUT_ACTION;
`else
  localparam bit HaltTimeoutAction = 0;
`endif

`ifdef RV_USER_MODE
  localparam int csr_cnt = 144;
`else
  localparam int csr_cnt = 139;
`endif

  logic recovery_state_en;
  recovery_state_t recovery_nxstate, recovery_state;

  rvdffiee #($bits(recovery_state_t)) fsm_state_ff
    (.*, .din(recovery_nxstate), .dout({recovery_state}), .en(recovery_state_en));

  // Consider the core faulty if the `faulty_core` is an invalid MuBi
  el2_mubi_t faulty_core_valid[3];
  for (genvar i=0; i<3; ++i) begin : gen_faulty_core
    assign faulty_core_valid[i] = mubi_invalid_to_true(faulty_core[i]);
  end

  assign pending = mubi_and3(mubi_not(el2_mubi_reg_comp(32'(recovery_state), 32'(IDLE))),
                             mubi_not(el2_mubi_reg_comp(32'(recovery_state), 32'h0)),
                             external_flag);

  // GPR and CSR counters
  logic [7:0] cnt_csr [3], cnt_nxtcsr [3];
  logic [5:0] cnt_gpr [3], cnt_nxtgpr [3];
  logic cnt_csr_clr[3], cnt_gpr_clr[3];
  logic cnt_csr_inc[3], cnt_gpr_inc[3];

  // Exec control
  logic int_mpc_debug_halt_req_veer;
  logic int_mpc_debug_halt_ack_veer, int_mpc_debug_halt_ack_veer_d;
  logic int_mpc_debug_run_req_veer;
  logic int_mpc_debug_run_ack_veer,  int_mpc_debug_run_ack_veer_d;
  logic int_mpc_reset_run_req_veer;
  el2_mubi_t dma_pending_d;

  for (genvar i=0; i < 3; ++i) begin : mux_exec_ctrl_signals
    assign mpc_debug_halt_req_veer[i] = recovery_state == IDLE | recovery_state == '0 ? ext_mpc_debug_halt_req_veer[i] : int_mpc_debug_halt_req_veer;
    assign mpc_debug_run_req_veer[i] = recovery_state == IDLE | recovery_state == '0 ? ext_mpc_debug_run_req_veer[i] : int_mpc_debug_run_req_veer;
    assign mpc_reset_run_req_veer[i] = recovery_state == IDLE | recovery_state == '0 ? ext_mpc_reset_run_req_veer[i] : int_mpc_reset_run_req_veer;
    assign ext_mpc_debug_halt_ack_veer[i] = mpc_debug_halt_ack_veer[i];
    assign ext_mpc_debug_run_ack_veer[i] = mpc_debug_run_ack_veer[i];
  end

  logic sync_rst_ns, sync_rst, sync_rst_en;

  assign sync_rst_en = recovery_state == RESET_CPU;
  assign sync_rst_ns = recovery_state == RESET_CPU &
                       (cnt_gpr[0][2] & cnt_gpr[1][2] & cnt_gpr[2][2]) &
                       !(cnt_gpr[0][3] & cnt_gpr[1][3] & cnt_gpr[2][3]);

  rvdffs #(1) sync_rst_l_ff (.*, .din(sync_rst_ns), .dout(sync_rst), .en(sync_rst_en));

  assign sync_rst_l = !sync_rst;
  // Gate the outputs in RESET_CPU, including when `recovery_state` is upset
  assign gate_outputs = mubi_or(el2_mubi_reg_comp(32'(recovery_state), 32'(RESET_CPU)),
                                mubi_from_bool(sync_rst));

  rvdff #(.WIDTH(2+$bits(el2_mubi_t))) cpu_exec_status_d (.*,
    .din ({int_mpc_debug_halt_ack_veer,   int_mpc_debug_run_ack_veer  , dma_pending  }),
    .dout({int_mpc_debug_halt_ack_veer_d, int_mpc_debug_run_ack_veer_d, dma_pending_d})
  );

  assign int_mpc_debug_halt_req_veer = recovery_state == HALT_CORES;
  assign int_mpc_debug_run_req_veer = recovery_state == RESTART_CPU;
  assign int_mpc_debug_halt_ack_veer = (mpc_debug_halt_ack_veer[0] | mubi_check_true(faulty_core_valid[0])) &
                                       (mpc_debug_halt_ack_veer[1] | mubi_check_true(faulty_core_valid[1])) &
                                       (mpc_debug_halt_ack_veer[2] | mubi_check_true(faulty_core_valid[2]));

  assign int_mpc_reset_run_req_veer = ~(recovery_state == RESET_CPU   |
                                        recovery_state == SET_FLAG_CC |
                                        recovery_state == WRITE_REG);

  rvtmr #(1) run_ack_tmr_m (.I(mpc_debug_run_ack_veer), .O(int_mpc_debug_run_ack_veer));

  // Halt timeout and cold reset
  logic halt_timeout_t;
  logic halt_timeout_c;
  logic halt_timeout_rst;
  el2_mubi_t cold_rst;
  el2_mubi_t halt_timeout_fatal;

  localparam bit HaltTimeoutEn  = HaltTimeoutCycles != 0;
  localparam bit HaltTimeoutRst = HaltTimeoutEn && (HaltTimeoutAction == 1);
  localparam int unsigned HaltCntW = HaltTimeoutEn ? $clog2(33'(HaltTimeoutCycles) + 33'd1) : 1;

  if (HaltTimeoutEn) begin : g_halt_timeout
    // Counts cycles spent in HALT_CORES, saturates at HaltTimeoutCycles and
    // is cleared in any other state. Triplicated and voted.
    logic [HaltCntW-1:0] halt_cnt [3];
    logic [HaltCntW-1:0] halt_cnt_voted[3];
    logic [HaltCntW-1:0] halt_cnt_ns[3];
    logic                halt_cnt_expired[3];
    logic                halt_cnt_expired_voted;

    for (genvar i=0; i<3; ++i) begin : halt_timeout_counters
      rvtmr #(HaltCntW) halt_cnt_tmr (.I(halt_cnt), .O(halt_cnt_voted[i]));
      rvdff #(HaltCntW) halt_cnt_ff (.*, .din(halt_cnt_ns[i]), .dout(halt_cnt[i]));
      assign halt_cnt_expired[i] = halt_cnt_voted[i] == '0;
      assign halt_cnt_ns[i]      = (recovery_state != HALT_CORES) ? HaltCntW'(HaltTimeoutCycles) :
                                   halt_cnt_expired[i] ? halt_cnt_voted[i] : HaltCntW'(halt_cnt_voted[i] - 1'b1);
    end

    // Once the timeout expires it stays asserted for as long as the FSM is in
    // HALT_CORES, so a late acknowledge does not resume the recovery.
    rvtmr #(1) halt_expired_tmr_m (.I(halt_cnt_expired), .O(halt_cnt_expired_voted));
    assign halt_timeout_t = (recovery_state == HALT_CORES) & halt_cnt_expired_voted;
    assign halt_timeout_c = (recovery_state != HALT_CORES) | !halt_cnt_expired_voted;
  end else begin : g_no_halt_timeout
    assign halt_timeout_t = 1'b0;
    assign halt_timeout_c = 1'b1;
  end

  assign halt_timeout_rst = halt_timeout_t & !halt_timeout_c & HaltTimeoutRst;
  for (genvar i=0; i < el2_mubi_pkg::El2MuBiWidth; ++i) begin : gen_halt_timeout_fatal
    if (el2_mubi_pkg::El2MuBiTrue[i])
      assign halt_timeout_fatal[i] = halt_timeout_t & !HaltTimeoutRst;
    else
      assign halt_timeout_fatal[i] = halt_timeout_c | HaltTimeoutRst;
  end

  if (HaltTimeoutRst) begin : g_cold_rst
    // Cold reset flag. Set when the halt timeout resets the cores without
    // recovery. While set, register restore is skipped and the cores restart
    // from rst_vec. Cleared when the FSM returns to IDLE.
    el2_mubi_t cold_rst_flag_r[3];
    el2_mubi_t cold_rst_flag;

    for (genvar i=0; i<3; ++i) begin : cold_rst_flag_logic
      el2_mubi_t cold_rst_flag_int;
      el2_mubi_t nxcold_rst_flag;
      rvdff #(El2MuBiWidth) cold_rst_flag_ff (.*,
        .din(nxcold_rst_flag),
        .dout(cold_rst_flag_r[i])
      );
      rvtmr #(El2MuBiWidth) cold_rst_flag_tmr (.I(cold_rst_flag_r), .O(cold_rst_flag_int));
      assign nxcold_rst_flag = halt_timeout_rst                   ? El2MuBiTrue  :
                               (recovery_state == IDLE)           ? El2MuBiFalse :
                               mubi_check_true(cold_rst_flag_int) ? El2MuBiTrue  : El2MuBiFalse;
    end

    rvtmr #(El2MuBiWidth) cold_rst_flag_final_tmr (.I(cold_rst_flag_r), .O(cold_rst_flag));
    assign cold_rst = cold_rst_flag;
  end else begin : g_no_cold_rst
    assign cold_rst = El2MuBiFalse;
  end

  // GPR/CSR State storage
  for (genvar i=0; i<3; ++i) begin : csr_address_counters
    logic [7:0] cnt_csr_int;
    rvdffsc #(8) cnt_csr_ff (.*, .din(cnt_nxtcsr[i]), .dout(cnt_csr[i]), .clear(cnt_csr_clr[i]), .en(1'b1));
    rvtmr #(8) cnt_csr_tmr (.I(cnt_csr), .O(cnt_csr_int));
    assign cnt_nxtcsr[i] = cnt_csr_inc[i] & !(cnt_csr[i] == 8'(csr_cnt)) ? 8'(cnt_csr_int + 8'h1) : cnt_csr_int;
    assign cnt_csr_clr[i] = (recovery_nxstate != recovery_state) & recovery_state_en;
  end

  for (genvar i=0; i<3; ++i) begin : gpr_address_counters
    logic [5:0] cnt_gpr_int;
    rvdffsc #(6) cnt_gpr_ff (.*, .din(cnt_nxtgpr[i]), .dout(cnt_gpr[i]), .clear(cnt_gpr_clr[i]), .en(1'b1));
    rvtmr #(6) cnt_gpr_tmr (.I(cnt_gpr), .O(cnt_gpr_int));
    assign cnt_nxtgpr[i] = cnt_gpr_inc[i] & !cnt_gpr[i][5] ? 6'(cnt_gpr_int + 6'h1) : cnt_gpr_int;
    assign cnt_gpr_clr[i] = (recovery_nxstate != recovery_state) & recovery_state_en;
  end

  // GPR and CSR access
  logic [31:0] csr_wrdata;
  logic [31:0] gpr_wrdata;

  for (genvar i=0; i < 3; ++i) begin : drive_csr_access_signals
    logic [11:0] csr_addr;
    el2_tmr_csr_addr_decode csr_cnt_to_csr_addr(.counter(cnt_csr[i]), .csr_addr(csr_addr));
    assign recovery_csr_en_veer[i] =
      (recovery_state == READ_REG) | (recovery_state == WRITE_REG) ? El2MuBiTrue : El2MuBiFalse;
    assign recovery_csr_wen_veer[i] = recovery_state == WRITE_REG ? 1'b1 : 1'b0;
    assign recovery_csr_wraddr_veer[i] = csr_addr;
    assign recovery_csr_wrdata_veer[i] = recovery_state == WRITE_REG ? csr_wrdata : 32'b0;
    assign recovery_csr_rdaddr_veer[i] = csr_addr;
  end

  for (genvar i=0; i < 3; ++i) begin : drive_gpr_access_signals
    assign recovery_gpr_en_veer[i] =
      (recovery_state == READ_REG) | (recovery_state == WRITE_REG) ? El2MuBiTrue : El2MuBiFalse;
    assign recovery_gpr_wen_veer[i] = recovery_state == WRITE_REG ? 1'b1 : 1'b0;
    assign recovery_gpr_wraddr_veer[i] = cnt_gpr[i][4:0];
    assign recovery_gpr_wrdata_veer[i] = recovery_state == WRITE_REG ? gpr_wrdata : 32'b0;
    assign recovery_gpr_rdaddr_veer[i] = cnt_gpr[i][4:0];
  end


  // GPR and CSR delayed value

  el2_mubi_t gpr_ready[3], csr_ready[3];
  el2_mubi_t all_gpr_ready, all_csr_ready;
  logic [31:0] recovery_gpr_rddata_veer_d[3];
  logic [31:0] recovery_csr_rddata_veer_d[3];
  for (genvar i=0; i < 3; ++i) begin : register_read_check
    rvdff #(.WIDTH(32)) csr_value_d_m (.*, .din(recovery_csr_rddata_veer[i]), .dout(recovery_csr_rddata_veer_d[i]));
    assign csr_ready[i] = el2_mubi_reg_comp(recovery_csr_rddata_veer[i], recovery_csr_rddata_veer_d[i]);
    rvdff #(.WIDTH(32)) gpr_value_d_m (.*, .din(recovery_gpr_rddata_veer[i]), .dout(recovery_gpr_rddata_veer_d[i]));
    assign gpr_ready[i] = el2_mubi_reg_comp(recovery_gpr_rddata_veer[i], recovery_gpr_rddata_veer_d[i]);
  end
  assign all_csr_ready = mubi_and(
                            mubi_and3(mubi_or(csr_ready[0], faulty_core_valid[0]),
                                      mubi_or(csr_ready[1], faulty_core_valid[1]),
                                      mubi_or(csr_ready[2], faulty_core_valid[2])),
                            mubi_or(el2_mubi_reg_comp(32'(recovery_state), 32'(READ_REG)),
                                    el2_mubi_reg_comp(32'(recovery_state), 32'(WRITE_REG))
                            )
                          );
  assign all_gpr_ready = mubi_and(
                            mubi_and3(mubi_or(gpr_ready[0], faulty_core_valid[0]),
                                      mubi_or(gpr_ready[1], faulty_core_valid[1]),
                                      mubi_or(gpr_ready[2], faulty_core_valid[2])),
                            mubi_or(el2_mubi_reg_comp(32'(recovery_state), 32'(READ_REG)),
                                    el2_mubi_reg_comp(32'(recovery_state), 32'(WRITE_REG))
                            )
                          );

  el2_mubi_t csr_fatal, gpr_fatal;
  el2_tmr_3way_fatal_check_mubi #(.Width(32)) verify_csr(.in(recovery_csr_rddata_veer_d),
                                                         .faulty_core(faulty_core_valid),
                                                         .fatal(csr_fatal));
  el2_tmr_3way_fatal_check_mubi #(.Width(32)) verify_gpr(.in(recovery_gpr_rddata_veer_d),
                                                         .faulty_core(faulty_core_valid),
                                                         .fatal(gpr_fatal));

  el2_mubi_t csr_ready_and_fatal, gpr_ready_and_fatal;
  assign csr_ready_and_fatal = el2_mubi_mux_el2_mubi_true(
    .sel(all_csr_ready), .match(csr_fatal), .mismatch(El2MuBiFalse));
  assign gpr_ready_and_fatal = el2_mubi_mux_el2_mubi_true(
    .sel(all_gpr_ready), .match(gpr_fatal), .mismatch(El2MuBiFalse));

  assign fatal_err = mubi_or3(.a(csr_ready_and_fatal), .b(gpr_ready_and_fatal), .c(halt_timeout_fatal));

  // GPR and CSR storage

  logic [38:0] csr_recovery_storage [csr_cnt];
  logic [38:0] csr_with_ecc_wr;
  logic [38:0] csr_with_ecc_rd;

  logic [csr_cnt-1:0] csr_we;
  logic [csr_cnt-1:0] csr_src;
  logic [csr_cnt:0] csr_re;
  rvtmr #(32) csr_tmr (.I(recovery_csr_rddata_veer_d), .O(csr_with_ecc_wr[0+:32]));
  rvecc_encode csr_ecc_enc (.din(csr_with_ecc_wr[0+:32]), .ecc_out(csr_with_ecc_wr[32+:7]));
  rvecc_decode csr_ecc_dec (
    .en(1'b1), .din(csr_with_ecc_rd[0+:32]), .ecc_in(csr_with_ecc_rd[32+:7]),
    .sed_ded(1'b0), .dout(csr_wrdata), .ecc_out(), .single_ecc_error(), .double_ecc_error() // TODO: Add ECC error to fatal error
  );

  for(genvar i=0; i < csr_cnt; ++i) begin : csr_reg_storage
    assign csr_we[i]  = (cnt_csr[0] == 8'(i)) & mubi_check_true(all_csr_ready) &
                        (recovery_state == READ_REG) & mubi_check_false(fatal_err);
    assign csr_src[i] = (cnt_csr[1] == 8'(i)) & mubi_check_true(all_csr_ready) &
                        (recovery_state == READ_REG) & mubi_check_false(fatal_err);
    assign csr_re[i]  = (cnt_csr[2] == 8'(i));
    logic [38:0] csr_recovery_storage_int;
    assign csr_recovery_storage_int = csr_src[i] ? csr_with_ecc_wr : csr_recovery_storage[i];
    rvdffs #(39) csr_recovery_storage_ff (.*, .din(csr_recovery_storage_int), .dout(csr_recovery_storage[i]), .en(csr_we[i]));
  end
  assign csr_re[csr_cnt] = (cnt_csr[2] == 8'(csr_cnt));
  // Wrap i = csr_cnt to CSR 0
  logic  csr_wrap;
  assign csr_wrap = (cnt_csr[2] == 8'(csr_cnt));
  always_comb begin
    csr_with_ecc_rd = '0;
    for (int i=0; i < csr_cnt; ++i) begin
      csr_with_ecc_rd |= ({39{csr_re[i]}} & csr_recovery_storage[i]);
    end
    csr_with_ecc_rd |= ({39{csr_wrap}} & csr_recovery_storage[0]);
  end

  logic [38:0] gpr_recovery_storage [32];
  logic [38:0] gpr_with_ecc_wr;
  logic [38:0] gpr_with_ecc_rd;

  logic [31:0] gpr_we;
  logic [31:0] gpr_src;
  logic [31:0] gpr_re;
  rvtmr #(32) gpr_tmr (.I(recovery_gpr_rddata_veer_d), .O(gpr_with_ecc_wr[0+:32]));
  rvecc_encode gpr_ecc_enc (.din(gpr_with_ecc_wr[0+:32]), .ecc_out(gpr_with_ecc_wr[32+:7]));
  rvecc_decode gpr_ecc_dec (
    .en(1'b1), .din(gpr_with_ecc_rd[0+:32]), .ecc_in(gpr_with_ecc_rd[32+:7]),
    .sed_ded(1'b0), .dout(gpr_wrdata), .ecc_out(), .single_ecc_error(), .double_ecc_error() // TODO: Add ECC error to fatal error
  );

  for(genvar i=0; i < 32; ++i) begin : gpr_reg_storage
    assign gpr_we[i]  = (cnt_gpr[0][4:0] == 5'(i)) & mubi_check_true(all_gpr_ready) &
                        (recovery_state == READ_REG) & mubi_check_false(fatal_err);
    assign gpr_src[i] = (cnt_gpr[1][4:0] == 5'(i)) & mubi_check_true(all_gpr_ready) &
                        (recovery_state == READ_REG) & mubi_check_false(fatal_err);
    assign gpr_re[i]  = (cnt_gpr[2][4:0] == 5'(i));
    logic [38:0] gpr_recovery_storage_int;
    assign gpr_recovery_storage_int = gpr_src[i] ? gpr_with_ecc_wr : gpr_recovery_storage[i];
    rvdffs #(39) gpr_recovery_storage_ff (.*, .din(gpr_recovery_storage_int), .dout(gpr_recovery_storage[i]), .en(gpr_we[i]));
  end
  always_comb begin
    gpr_with_ecc_rd = '0;
    for (int i=0; i < 32; ++i) begin
      gpr_with_ecc_rd |= ({39{gpr_re[i]}} & gpr_recovery_storage[i]);
    end
  end

  for(genvar i=0; i < 3; ++i) begin : cnt_inc_logic
    assign cnt_csr_inc[i] = recovery_state == READ_REG ? csr_with_ecc_wr == csr_with_ecc_rd & mubi_check_true(all_csr_ready) :
      recovery_state == WRITE_REG ? csr_wrdata == recovery_csr_rddata_veer[i] & mubi_check_true(all_csr_ready) : 1'b1;
    assign cnt_gpr_inc[i] = recovery_state == READ_REG ? gpr_with_ecc_wr == gpr_with_ecc_rd & mubi_check_true(all_gpr_ready) :
      recovery_state == WRITE_REG ? gpr_wrdata == recovery_gpr_rddata_veer[i] & mubi_check_true(all_gpr_ready) : 1'b1;
  end

  // PC storage
  logic        pc_we;
  logic [31:1] dec_tlu_npc_veer_int;
  logic [38:0] pc_with_ecc_wr;
  logic [38:0] pc_with_ecc_rd;
  logic [31:0] pc_rdata_raw;
  logic [31:1] pc_rdata;

  rvtmr #(31) pc_tmr (.I(dec_tlu_npc_veer), .O(dec_tlu_npc_veer_int[1+:31])); // TODO: Detect fatal disagreement
  assign pc_with_ecc_wr[1+:31] = recovery_state == 0 ? rst_vec : dec_tlu_npc_veer_int;
  assign pc_with_ecc_wr[0] = 0;
  rvecc_encode pc_ecc_enc (.din(pc_with_ecc_wr[0+:32]), .ecc_out(pc_with_ecc_wr[32+:7]));
  rvecc_decode pc_ecc_dec (
    .en(1'b1), .din(pc_with_ecc_rd[0+:32]), .ecc_in(pc_with_ecc_rd[32+:7]),
    .sed_ded(1'b0), .dout(pc_rdata_raw), .ecc_out(), .single_ecc_error(), .double_ecc_error() // TODO: Add ECC error to fatal error
  );
  assign pc_rdata = pc_rdata_raw[31:1];

  assign pc_we = (recovery_state == READ_REG | recovery_state == 0);
  rvdffs #(39) pc_recovery_storage_ff (.*, .din(pc_with_ecc_wr), .dout(pc_with_ecc_rd), .en(pc_we));

  // PC restoration via the reset vector. A cold reset starts from rst_vec.
  for(genvar i=0; i<3; ++i) begin : reset_vector
    assign rst_vec_veer[i] = (recovery_state != IDLE & recovery_state != 0 & mubi_check_false(cold_rst)) ? pc_rdata : rst_vec;
  end

  // MCPC storage

  logic        pause_counter_reg_we;
  logic [31:0] pause_counter_int;
  logic [38:0] pause_counter_with_ecc_wr;
  logic [38:0] pause_counter_with_ecc_rd;
  logic [31:0] pause_counter_raw;
  logic        pause_state_reg_we;
  logic [ 2:0] pause_state_diff;
  logic [ 2:0] pause_state_int;
  logic [ 2:0] pause_state_raw;

  rvtmr #(32) pause_counter_tmr(.I(recovery_pause_rddata_veer), .O(pause_counter_int));
  assign pause_counter_with_ecc_wr[0+:32] = pause_counter_int;
  rvecc_encode pause_counter_ecc_enc (.din(pause_counter_with_ecc_wr[0+:32]), .ecc_out(pause_counter_with_ecc_wr[32+:7]));
  rvecc_decode pause_counter_ecc_dec (
    .en(1'b1), .din(pause_counter_with_ecc_rd[0+:32]), .ecc_in(pause_counter_with_ecc_rd[32+:7]),
    .sed_ded(1'b0), .dout(pause_counter_raw), .ecc_out(), .single_ecc_error(), .double_ecc_error() // TODO: Add ECC error to fatal error
  );

  assign pause_counter_reg_we = recovery_state == READ_REG;
  rvdffs #(39) pause_counter_storage_ff(
    .*,
    .din(pause_counter_with_ecc_wr),
    .dout(pause_counter_with_ecc_rd),
    .en(pause_counter_reg_we)
  );

  for(genvar i=0; i<3; ++i) begin : pause_state_logic
    logic pause_state_rdata;
    logic pause_state_reg;
    rvtmr #(1) pause_state_rdata_tmr (.I(recovery_pause_state_rddata_veer), .O(pause_state_rdata));
    rvtmr #(1) pause_state_reg_tmr (.I({pause_state_raw[0], pause_state_raw[1], pause_state_raw[2]}), .O(pause_state_reg));
    assign pause_state_diff[i] = pause_state_reg != pause_state_raw[i];
    assign pause_state_int[i] = recovery_state == READ_REG ? pause_state_rdata : pause_state_reg;
  end

  assign pause_state_reg_we = recovery_state == READ_REG | (|pause_state_diff);
  rvdffs #(3) pause_state_storage_ff(
    .*,
    .din(pause_state_int),
    .dout(pause_state_raw),
    .en(pause_state_reg_we)
  );

  for(genvar i=0; i<3; ++i) begin : MCPC_logic
    logic  pause_state_final;
    rvtmr #(1) pause_state_tmr (.I({pause_state_raw[0], pause_state_raw[1], pause_state_raw[2]}), .O(pause_state_final));
    assign recovery_pause_write_veer[i] = recovery_state == WRITE_REG;
    assign recovery_pause_wrdata_veer[i] = pause_counter_raw;
    assign recovery_pause_state_wrdata_veer[i] = pause_state_final;
  end

  // Privilege mode storage
  //
  // Resetting the cores puts them in machine mode, so the privilege mode
  // they were halted in is saved in READ_REG and restored in WRITE_REG.
  // Stored triplicated and kept in agreement, like the pause state.
  logic        priv_mode_reg_we;
  logic [ 2:0] priv_mode_diff;
  logic [ 2:0] priv_mode_int;
  logic [ 2:0] priv_mode_raw;

  for(genvar i=0; i<3; ++i) begin : priv_mode_logic
    logic priv_mode_rdata;
    logic priv_mode_reg;
    rvtmr #(1) priv_mode_rdata_tmr (.I(recovery_priv_mode_rddata_veer), .O(priv_mode_rdata));
    rvtmr #(1) priv_mode_reg_tmr (.I({priv_mode_raw[0], priv_mode_raw[1], priv_mode_raw[2]}), .O(priv_mode_reg));
    assign priv_mode_diff[i] = priv_mode_reg != priv_mode_raw[i];
    assign priv_mode_int[i] = recovery_state == READ_REG ? priv_mode_rdata : priv_mode_reg;
  end

  assign priv_mode_reg_we = recovery_state == READ_REG | (|priv_mode_diff);
  rvdffs #(3) priv_mode_storage_ff(
    .*,
    .din(priv_mode_int),
    .dout(priv_mode_raw),
    .en(priv_mode_reg_we)
  );

  for(genvar i=0; i<3; ++i) begin : priv_mode_restore
    logic  priv_mode_final;
    rvtmr #(1) priv_mode_tmr (.I({priv_mode_raw[0], priv_mode_raw[1], priv_mode_raw[2]}), .O(priv_mode_final));
    assign recovery_priv_mode_write_veer[i] = recovery_state == WRITE_REG;
    assign recovery_priv_mode_wrdata_veer[i] = priv_mode_final;
  end

  // Flags
  el2_mubi_t read_reg_flag_r[3];
  el2_mubi_t cpu_clear_flag_r[3];
  el2_mubi_t state_recovered_flag_r[3];
  el2_mubi_t cpu_running_flag_r[3];

  for (genvar i=0; i<3; ++i) begin : flag_logic
    // Read flag
    el2_mubi_t read_reg_flag_int;
    el2_mubi_t nxread_reg_flag;
    logic read_reg_flag_clr;
    rvdff #(El2MuBiWidth) read_reg_flag_ff (.*,
      .din(nxread_reg_flag),
      .dout(read_reg_flag_r[i])
    );
    rvtmr #(El2MuBiWidth) read_reg_flag_tmr (.I(read_reg_flag_r), .O(read_reg_flag_int));
    assign nxread_reg_flag = el2_mubi_mux_el2_mubi_true(
      .sel(el2_mubi_reg_comp(32'(recovery_state), 32'(SET_FLAG_RD))),
      .match(El2MuBiTrue),
      .mismatch(el2_mubi_mux_el2_mubi_true(
          .sel(el2_mubi_reg_comp(32'(recovery_state), 32'(CLEAR_FLAG_RD))),
          .match(El2MuBiFalse),
          .mismatch(el2_mubi_mux_el2_mubi_true(
              .sel(el2_mubi_reg_comp(32'(read_reg_flag_int), 32'h0)),
              .match(El2MuBiFalse),
              .mismatch(read_reg_flag_int)
            )
          )
        )
      )
    );

    // CPU clear flag
    el2_mubi_t cpu_clear_flag_int;
    el2_mubi_t nxcpu_clear_flag;
    logic cpu_clear_flag_clr;
    rvdff #(El2MuBiWidth) cpu_clear_flag_ff (.*,
      .din(nxcpu_clear_flag),
      .dout(cpu_clear_flag_r[i])
    );
    rvtmr #(El2MuBiWidth) cpu_clear_flag_tmr (.I(cpu_clear_flag_r), .O(cpu_clear_flag_int));
    assign nxcpu_clear_flag = el2_mubi_mux_el2_mubi_true(
      .sel(el2_mubi_reg_comp(32'(recovery_state), 32'(SET_FLAG_CC))),
      .match(El2MuBiTrue),
      .mismatch(el2_mubi_mux_el2_mubi_true(
          .sel(el2_mubi_reg_comp(32'(recovery_state), 32'(CLEAR_FLAG_CC))),
          .match(El2MuBiFalse),
          .mismatch(el2_mubi_mux_el2_mubi_true(
              .sel(el2_mubi_reg_comp(32'(cpu_clear_flag_int), 32'h0)),
              .match(El2MuBiFalse),
              .mismatch(cpu_clear_flag_int)
            )
          )
        )
      )
    );

    // State recoverd flag
    el2_mubi_t state_recovered_flag_int;
    el2_mubi_t nxstate_recovered_flag;
    logic state_recovered_flag_clr;
    rvdff #(El2MuBiWidth) state_recovered_flag_ff (.*,
          .din(nxstate_recovered_flag),
          .dout(state_recovered_flag_r[i])
    );
    rvtmr #(El2MuBiWidth) state_recovered_flag_tmr (.I(state_recovered_flag_r), .O(state_recovered_flag_int));
    assign nxstate_recovered_flag = el2_mubi_mux_el2_mubi_true(
      .sel(el2_mubi_reg_comp(32'(recovery_state), 32'(SET_FLAG_SR))),
      .match(El2MuBiTrue),
      .mismatch(el2_mubi_mux_el2_mubi_true(
          .sel(el2_mubi_reg_comp(32'(recovery_state), 32'(CLEAR_FLAG_SR))),
          .match(El2MuBiFalse),
          .mismatch(el2_mubi_mux_el2_mubi_true(
              .sel(el2_mubi_reg_comp(32'(state_recovered_flag_int), 32'h0)),
              .match(El2MuBiFalse),
              .mismatch(state_recovered_flag_int)
            )
          )
        )
      )
    );

    // CPU running flag
    el2_mubi_t cpu_running_flag_int;
    el2_mubi_t nxcpu_running_flag;
    logic cpu_running_flag_clr;
    rvdff #(El2MuBiWidth) cpu_running_flag_ff (.*,
          .din(nxcpu_running_flag),
          .dout(cpu_running_flag_r[i])
    );
    rvtmr #(El2MuBiWidth) cpu_running_flag_tmr (.I(cpu_running_flag_r), .O(cpu_running_flag_int));
    assign nxcpu_running_flag = el2_mubi_mux_el2_mubi_true(
      .sel(el2_mubi_reg_comp(32'(recovery_state), 32'(SET_FLAG_CR))),
      .match(El2MuBiTrue),
      .mismatch(el2_mubi_mux_el2_mubi_true(
          .sel(el2_mubi_reg_comp(32'(recovery_state), 32'(CLEAR_FLAG_CR))),
          .match(El2MuBiFalse),
          .mismatch(el2_mubi_mux_el2_mubi_true(
              .sel(el2_mubi_reg_comp(32'(cpu_running_flag_int), 32'h0)),
              .match(El2MuBiFalse),
              .mismatch(cpu_running_flag_int)
            )
          )
        )
      )
    );
  end

  el2_mubi_t read_reg_flag;
  rvtmr #(El2MuBiWidth) read_reg_flag_final_tmr (.I(read_reg_flag_r), .O(read_reg_flag));
  el2_mubi_t cpu_clear_flag;
  rvtmr #(El2MuBiWidth) cpu_clear_flag_final_tmr (.I(cpu_clear_flag_r), .O(cpu_clear_flag));
  el2_mubi_t state_recovered_flag;
  rvtmr #(El2MuBiWidth) state_recovered_flag_final_tmr (.I(state_recovered_flag_r), .O(state_recovered_flag));
  el2_mubi_t cpu_running_flag;
  rvtmr #(El2MuBiWidth) cpu_running_flag_final_tmr (.I(cpu_running_flag_r), .O(cpu_running_flag));

  assign clear_external_flag = el2_mubi_reg_comp(32'(recovery_state), 32'(CLEAR_FLAG_ERR));

  // Recovery state Machine
  always_comb begin : RECOVERY_SM
    recovery_nxstate = IDLE;
    recovery_state_en = 1'b0;
    case(recovery_state)
      IDLE: begin : idle
        recovery_nxstate = el2_mubi_mux_recovery_state_true(.sel(external_flag), .match(HALT_CORES), .mismatch(IDLE));
        recovery_state_en = mubi_check_true(external_flag);
      end
      HALT_CORES: begin : halt_cores
        recovery_nxstate = halt_timeout_rst ? SET_FLAG_RD : READ_REG;
        recovery_state_en = ((int_mpc_debug_halt_ack_veer & int_mpc_debug_halt_ack_veer_d) &
                             (mubi_check_false(dma_pending) & mubi_check_false(dma_pending_d)) &
                             !halt_timeout_t & halt_timeout_c) | halt_timeout_rst;
      end
      READ_REG: begin : read_reg
        recovery_nxstate = SET_FLAG_RD;
        recovery_state_en = (cnt_gpr[0][5] & cnt_gpr[1][5] & cnt_gpr[2][5]) &
          (cnt_csr[0] == 8'(csr_cnt) & cnt_csr[1] == 8'(csr_cnt) & cnt_csr[2] == 8'(csr_cnt));
      end
      SET_FLAG_RD: begin : set_flag_rd
        recovery_nxstate = el2_mubi_mux_recovery_state_true(.sel(read_reg_flag), .match(RESET_CPU), .mismatch(SET_FLAG_RD));
        recovery_state_en = mubi_check_true(read_reg_flag);
      end
      RESET_CPU: begin : reset_cpu
        recovery_nxstate = SET_FLAG_CC;
        recovery_state_en = (cnt_gpr[0][3] & cnt_gpr[1][3] & cnt_gpr[2][3]) & (cnt_gpr[0][2] & cnt_gpr[1][2] & cnt_gpr[2][2]);
      end
      SET_FLAG_CC: begin : set_flag_cc
        recovery_nxstate = el2_mubi_3mux_recovery_state(.sel(cold_rst), .true(SET_FLAG_SR), .false(WRITE_REG), .mismatch(SET_FLAG_CC));
        recovery_state_en = mubi_check_true(cpu_clear_flag);
      end
      WRITE_REG: begin : write_reg
        recovery_nxstate = SET_FLAG_SR;
        recovery_state_en = ((cnt_gpr[0][5] & cnt_gpr[1][5] & cnt_gpr[2][5]) &
          (cnt_csr[0] == 8'(csr_cnt) & cnt_csr[1] == 8'(csr_cnt) & cnt_csr[2] == 8'(csr_cnt)));
      end
      SET_FLAG_SR: begin : set_flag_sr
        recovery_nxstate = el2_mubi_mux_recovery_state_true(.sel(state_recovered_flag), .match(RESTART_CPU), .mismatch(SET_FLAG_SR));
        recovery_state_en = mubi_check_true(state_recovered_flag);
      end
      RESTART_CPU: begin : restart_cpu
        recovery_nxstate = SET_FLAG_CR;
        recovery_state_en = (int_mpc_debug_run_ack_veer & int_mpc_debug_run_ack_veer_d);
      end
      SET_FLAG_CR: begin : set_flag_cr
        recovery_nxstate = el2_mubi_mux_recovery_state_true(.sel(cpu_running_flag), .match(CLEAR_FLAG_ERR), .mismatch(SET_FLAG_CR));
        recovery_state_en = mubi_check_true(cpu_running_flag);
      end
      CLEAR_FLAG_ERR: begin : clear_flag_err
        recovery_nxstate = el2_mubi_mux_recovery_state_false(.sel(external_flag), .match(CLEAR_FLAG_RD), .mismatch(CLEAR_FLAG_ERR));
        recovery_state_en = mubi_check_false(external_flag);
      end
      CLEAR_FLAG_RD: begin : clear_flag_rd
        recovery_nxstate = el2_mubi_mux_recovery_state_false(.sel(read_reg_flag), .match(CLEAR_FLAG_CC), .mismatch(CLEAR_FLAG_RD));
        recovery_state_en = mubi_check_false(read_reg_flag);
      end
      CLEAR_FLAG_CC: begin : clear_flag_cc
        recovery_nxstate = el2_mubi_mux_recovery_state_false(.sel(cpu_clear_flag), .match(CLEAR_FLAG_SR), .mismatch(CLEAR_FLAG_CC));
        recovery_state_en = mubi_check_false(cpu_clear_flag);
      end
      CLEAR_FLAG_SR: begin : clear_flag_sr
        recovery_nxstate = el2_mubi_mux_recovery_state_false(.sel(state_recovered_flag), .match(CLEAR_FLAG_CR), .mismatch(CLEAR_FLAG_SR));
        recovery_state_en = mubi_check_false(state_recovered_flag);
      end
      CLEAR_FLAG_CR: begin : clear_flag_cr
        recovery_nxstate = el2_mubi_mux_recovery_state_false(.sel(cpu_running_flag), .match(IDLE), .mismatch(CLEAR_FLAG_CR));
        recovery_state_en = mubi_check_false(cpu_running_flag);
      end
      default: begin : invalid
        case({
              mubi_check_false(cpu_running_flag),
              mubi_check_false(state_recovered_flag),
              mubi_check_false(cpu_clear_flag),
              mubi_check_false(cold_rst),
              mubi_check_false(read_reg_flag),
              mubi_check_false(external_flag),
              mubi_check_true(cpu_running_flag),
              mubi_check_true(state_recovered_flag),
              mubi_check_true(cpu_clear_flag),
              mubi_check_true(cold_rst),
              mubi_check_true(read_reg_flag),
              mubi_check_true(external_flag)})
          12'b111111_000000,
          12'b111011_000100: begin : invalid_to_idle
            recovery_nxstate = IDLE;
            recovery_state_en = 1'b1;
          end
          12'b111110_000001: begin : invalid_to_halt_cores
            recovery_nxstate = HALT_CORES;
            recovery_state_en = 1'b1;
          end
          12'b111100_000011: begin : invalid_to_disable_cpu_start_after_reset
            recovery_nxstate = RESET_CPU;
            recovery_state_en = 1'b1;
          end
          12'b110100_001011: begin : invalid_to_write_regs
            recovery_nxstate = WRITE_REG;
            recovery_state_en = 1'b1;
          end
          12'b110000_001111: begin : invalid_to_set_flag_sr
            recovery_nxstate = SET_FLAG_SR;
            recovery_state_en = 1'b1;
          end
          12'b100100_011011,
          12'b100000_011111: begin : invalid_to_restart_cpu
            recovery_nxstate = RESTART_CPU;
            recovery_state_en = 1'b1;
          end
          12'b000100_111011,
          12'b000000_111111: begin : invalid_to_clear_err
            recovery_nxstate = CLEAR_FLAG_ERR;
            recovery_state_en = 1'b1;
          end
          12'b000101_111010,
          12'b000001_111110: begin : invalid_to_clear_rd
            recovery_nxstate = CLEAR_FLAG_RD;
            recovery_state_en = 1'b1;
          end
          12'b000111_111000,
          12'b000011_111100: begin : invalid_to_clear_cc
            recovery_nxstate = CLEAR_FLAG_CC;
            recovery_state_en = 1'b1;
          end
          12'b001111_110000,
          12'b001011_110100: begin : invalid_to_clear_sr
            recovery_nxstate = CLEAR_FLAG_SR;
            recovery_state_en = 1'b1;
          end
          12'b011111_100000,
          12'b011011_100100: begin : invalid_to_clear_cr
            recovery_nxstate = CLEAR_FLAG_CR;
            recovery_state_en = 1'b1;
          end
          default: begin : unknown_flag_states
          end
        endcase
      end
    endcase
  end

endmodule

module el2_tmr_csr_addr_decode
(
    input  logic [ 7:0] counter,
    output logic [11:0] csr_addr
);

  // To generate MU mode CSR decode logic
  // 1.  csrrecovery -in csrdecode_mu > csrrecovery_mu.e
  // 2.  espresso -Dso -oeqntott csrrecovery_mu.e | ./addassign > csrrecovery_mu.svh
  // To generate M-only mode CSR decode logic
  // 1.  csrrecovery -in csrdecode_m > csrrecovery_m.e
  // 2.  espresso -Dso -oeqntott csrrecovery_m.e | ./addassign > csrrecovery_m.svh
`ifdef RV_USER_MODE
  `include "csrrecovery_mu.svh"
`else
  `include "csrrecovery_m.svh"
`endif
endmodule

function automatic el2_tmr_pkg::recovery_state_t el2_mubi_mux_recovery_state_true (
    el2_mubi_pkg::el2_mubi_t sel, el2_tmr_pkg::recovery_state_t match, el2_tmr_pkg::recovery_state_t mismatch
  );
  el2_tmr_pkg::recovery_state_t steps [el2_mubi_pkg::El2MuBiWidth];
  steps[0] = el2_mubi_pkg::El2MuBiTrue[0] == sel[0] ? match : mismatch;
  for (int i=1; i < el2_mubi_pkg::El2MuBiWidth; ++i) begin
    steps[i] = el2_mubi_pkg::El2MuBiTrue[i] == sel[i] ? steps[i-1] : mismatch;
  end
  return steps[el2_mubi_pkg::El2MuBiWidth-1];
endfunction : el2_mubi_mux_recovery_state_true

function automatic el2_tmr_pkg::recovery_state_t el2_mubi_mux_recovery_state_false (
    el2_mubi_pkg::el2_mubi_t sel, el2_tmr_pkg::recovery_state_t match, el2_tmr_pkg::recovery_state_t mismatch
  );
  el2_tmr_pkg::recovery_state_t steps [el2_mubi_pkg::El2MuBiWidth];
  steps[0] = el2_mubi_pkg::El2MuBiFalse[0] == sel[0] ? match : mismatch;
  for (int i=1; i < el2_mubi_pkg::El2MuBiWidth; ++i) begin
    steps[i] = el2_mubi_pkg::El2MuBiFalse[i] == sel[i] ? steps[i-1] : mismatch;
  end
  return steps[el2_mubi_pkg::El2MuBiWidth-1];
endfunction : el2_mubi_mux_recovery_state_false

function automatic el2_tmr_pkg::recovery_state_t el2_mubi_3mux_recovery_state (
    el2_mubi_pkg::el2_mubi_t sel,
    el2_tmr_pkg::recovery_state_t true,
    el2_tmr_pkg::recovery_state_t false,
    el2_tmr_pkg::recovery_state_t mismatch
  );
  localparam int ChainLength = el2_mubi_pkg::El2MuBiWidth - 1;
  el2_tmr_pkg::recovery_state_t steps_t [ChainLength];
  el2_tmr_pkg::recovery_state_t steps_c [ChainLength];
  el2_tmr_pkg::recovery_state_t value;
  steps_t[0] = el2_mubi_pkg::El2MuBiTrue[0]  == sel[0] ? true : mismatch;
  steps_c[0] = el2_mubi_pkg::El2MuBiFalse[0] == sel[0] ? false : mismatch;
  for (int i=1; i < ChainLength; ++i) begin
    steps_t[i] = el2_mubi_pkg::El2MuBiTrue[i]  == sel[i] ? steps_t[i-1] : mismatch;
    steps_c[i] = el2_mubi_pkg::El2MuBiFalse[i] == sel[i] ? steps_c[i-1] : mismatch;
  end
  el2_mubi_3mux_recovery_state = el2_mubi_pkg::El2MuBiTrue[ChainLength]  == sel[ChainLength] ?
      steps_t[ChainLength-1] : steps_c[ChainLength-1];
endfunction : el2_mubi_3mux_recovery_state

function automatic el2_mubi_pkg::el2_mubi_t el2_mubi_reg_comp (
    logic [31:0] a, logic [31:0] b
  );
  logic [el2_mubi_pkg::El2MuBiWidth-1:0] out;
  logic t, c;
  t = a == b;
  c = a != b;
  for (int i=0; i < el2_mubi_pkg::El2MuBiWidth; ++i) begin
    out[i] = el2_mubi_pkg::El2MuBiTrue[i] ? t : c;
  end
  return el2_mubi_pkg::el2_mubi_t'(out);
endfunction : el2_mubi_reg_comp

`endif

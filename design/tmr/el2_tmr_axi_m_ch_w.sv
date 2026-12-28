// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Antmicro <www.antmicro.com>

`ifdef RV_TRIPLE_MODULAR_REDUNDANCY_ENABLE

module el2_tmr_axi_m_ch_w # (
  parameter unsigned DataWidth  = 64
) (

  input  logic  clk_i,
  input  logic  rst_ni,

  // W channel input A
  input  logic                     a_s_axi_wvalid_i,
  output logic                     a_s_axi_wready_o,
  input  logic [DataWidth-1:0]     a_s_axi_wdata_i,
  input  logic [DataWidth/8-1:0]   a_s_axi_wstrb_i,
  input  logic                     a_s_axi_wlast_i,

  // W channel input B
  input  logic                     b_s_axi_wvalid_i,
  output logic                     b_s_axi_wready_o,
  input  logic [DataWidth-1:0]     b_s_axi_wdata_i,
  input  logic [DataWidth/8-1:0]   b_s_axi_wstrb_i,
  input  logic                     b_s_axi_wlast_i,

  // W channel input C
  input  logic                     c_s_axi_wvalid_i,
  output logic                     c_s_axi_wready_o,
  input  logic [DataWidth-1:0]     c_s_axi_wdata_i,
  input  logic [DataWidth/8-1:0]   c_s_axi_wstrb_i,
  input  logic                     c_s_axi_wlast_i,

  // Core active
  input  el2_mubi_pkg::el2_mubi_t  core_active_i[3],

  // Channel fault output
  output el2_mubi_pkg::el2_mubi_t  a_s_axi_fault_o,
  output el2_mubi_pkg::el2_mubi_t  b_s_axi_fault_o,
  output el2_mubi_pkg::el2_mubi_t  c_s_axi_fault_o,

  // External fault input
  input  el2_mubi_pkg::el2_mubi_t  a_s_axi_fault_i,
  input  el2_mubi_pkg::el2_mubi_t  b_s_axi_fault_i,
  input  el2_mubi_pkg::el2_mubi_t  c_s_axi_fault_i,

  // Fault clear
  input  el2_mubi_pkg::el2_mubi_t  a_s_axi_fault_clr_i,
  input  el2_mubi_pkg::el2_mubi_t  b_s_axi_fault_clr_i,
  input  el2_mubi_pkg::el2_mubi_t  c_s_axi_fault_clr_i,

  // W channel output
  output logic                     m_axi_wvalid_o,
  input  logic                     m_axi_wready_i,
  output logic [DataWidth-1:0]     m_axi_wdata_o,
  output logic [DataWidth/8-1:0]   m_axi_wstrb_o,
  output logic                     m_axi_wlast_o
);
  import el2_mubi_pkg::*;

  el2_mubi_t a_s_axi_enable;
  el2_mubi_t b_s_axi_enable;
  el2_mubi_t c_s_axi_enable;

  el2_mubi_t fault_wvalid [3];
  el2_mubi_t fault_wdata  [3];
  el2_mubi_t fault_wstrb  [3];
  el2_mubi_t fault_wlast  [3];

  el2_mubi_t fault_d   [3];
  el2_mubi_t fault_q   [3];
  el2_mubi_t fault_clr [3];

  el2_mubi_t crit_wvalid;
  el2_mubi_t crit_wdata;
  el2_mubi_t crit_wstrb;
  el2_mubi_t crit_wlast;

  el2_mubi_t crit_any;
  el2_mubi_t fault_maj;

  logic m_axi_wvalid;

  // ......................................................
  // Voters

  el2_tmr_voter #(.Width(1)) x_voter_wvalid (
    .in_a     (a_s_axi_wvalid_i),
    .in_b     (b_s_axi_wvalid_i),
    .in_c     (c_s_axi_wvalid_i),

    .en_a     (a_s_axi_enable),
    .en_b     (b_s_axi_enable),
    .en_c     (c_s_axi_enable),

    .out      (m_axi_wvalid),

    .fault_a  (fault_wvalid[0]),
    .fault_b  (fault_wvalid[1]),
    .fault_c  (fault_wvalid[2]),

    .critical (crit_wvalid)
  );

  el2_tmr_voter #(.Width($bits(m_axi_wdata_o))) x_voter_wdata (
    .in_a     (a_s_axi_wdata_i),
    .in_b     (b_s_axi_wdata_i),
    .in_c     (c_s_axi_wdata_i),

    .en_a     (a_s_axi_enable),
    .en_b     (b_s_axi_enable),
    .en_c     (c_s_axi_enable),

    .out      (m_axi_wdata_o),

    .fault_a  (fault_wdata[0]),
    .fault_b  (fault_wdata[1]),
    .fault_c  (fault_wdata[2]),

    .critical (crit_wdata)
  );

  el2_tmr_voter #(.Width($bits(m_axi_wstrb_o))) x_voter_wstrb (
    .in_a     (a_s_axi_wstrb_i),
    .in_b     (b_s_axi_wstrb_i),
    .in_c     (c_s_axi_wstrb_i),

    .en_a     (a_s_axi_enable),
    .en_b     (b_s_axi_enable),
    .en_c     (c_s_axi_enable),

    .out      (m_axi_wstrb_o),

    .fault_a  (fault_wstrb[0]),
    .fault_b  (fault_wstrb[1]),
    .fault_c  (fault_wstrb[2]),

    .critical (crit_wstrb)
  );

  el2_tmr_voter #(.Width($bits(m_axi_wlast_o))) x_voter_wlast (
    .in_a     (a_s_axi_wlast_i),
    .in_b     (b_s_axi_wlast_i),
    .in_c     (c_s_axi_wlast_i),

    .en_a     (a_s_axi_enable),
    .en_b     (b_s_axi_enable),
    .en_c     (c_s_axi_enable),

    .out      (m_axi_wlast_o),

    .fault_a  (fault_wlast[0]),
    .fault_b  (fault_wlast[1]),
    .fault_c  (fault_wlast[2]),

    .critical (crit_wlast)
  );

  // ......................................................
  // valid gate

  // A tree-like structure of multi-bit OR gates
  el2_mubi_t crit_l0;
  el2_mubi_t crit_l1;

  assign crit_l0  = mubi_or(crit_wvalid, crit_wdata);
  assign crit_l1  = mubi_or(crit_wstrb,  crit_wlast);

  assign crit_any = mubi_or3(crit_l0, crit_l1, fault_maj);

  // Valid gate
  assign m_axi_wvalid_o = m_axi_wvalid & mubi_check_false(crit_any);

  // ......................................................
  // ready passthrough

  // TODO: Is it worth gating ready with fault ?
  assign a_s_axi_wready_o = m_axi_wready_i;
  assign b_s_axi_wready_o = m_axi_wready_i;
  assign c_s_axi_wready_o = m_axi_wready_i;

  // ......................................................
  // Local and external fault OR gates

  el2_mubi_t fault_local_d[3];

  generate for (genvar i=0; i<3; i=i+1) begin : fault_gates
    el2_mubi_t fault_l0;
    el2_mubi_t fault_l1;

    // A tree-like structure of multi-bit OR gates
    assign fault_l0  = mubi_or(fault_wvalid[i], fault_wdata[i]);
    assign fault_l1  = mubi_or(fault_wstrb [i], fault_wlast[i]);

    assign fault_local_d[i] = mubi_or(fault_l0, fault_l1);

  end endgenerate

  // Final fault state
  assign fault_d[0] = mubi_or(a_s_axi_fault_i, fault_local_d[0]);
  assign fault_d[1] = mubi_or(b_s_axi_fault_i, fault_local_d[1]);
  assign fault_d[2] = mubi_or(c_s_axi_fault_i, fault_local_d[2]);

  // ......................................................
  // Fault state register

  assign fault_clr[0] = a_s_axi_fault_clr_i;
  assign fault_clr[1] = b_s_axi_fault_clr_i;
  assign fault_clr[2] = c_s_axi_fault_clr_i;

  generate for (genvar i=0; i<3; i=i+1) begin : fault_ff
    el2_tmr_fault_storage storage (
      .clk      (clk_i),
      .rst_l    (rst_ni),
      .fault_i  (fault_d[i]),
      .fault_o  (fault_q[i]),
      .clr_i    (fault_clr[i])
    );
  end endgenerate

  rvtmr #(.WIDTH($bits(el2_mubi_t))) fault_maj_tmr (
    .I (fault_q),
    .O (fault_maj)
  );

  // Fault outputs (registered)
  assign a_s_axi_fault_o = fault_q[0];
  assign b_s_axi_fault_o = fault_q[1];
  assign c_s_axi_fault_o = fault_q[2];

  // Voter input enable
  assign a_s_axi_enable = mubi_and(mubi_not(fault_q[0]), core_active_i[0]);
  assign b_s_axi_enable = mubi_and(mubi_not(fault_q[1]), core_active_i[1]);
  assign c_s_axi_enable = mubi_and(mubi_not(fault_q[2]), core_active_i[2]);

endmodule

`endif

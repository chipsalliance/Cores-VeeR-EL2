// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Antmicro <www.antmicro.com>

module tb_top_tmr #(
  `include "el2_param.vh"
);

import tb_top_pkg::*;
import el2_mubi_pkg::*;
import el2_tmr_pkg::*;

// ============================================================================

localparam PRE_RESET_STATE_CLK_CNT = 20;
localparam RESET_ASSERTED_CLK_CNT = 50;

el2_mubi_t tmr_fatal;
el2_mubi_t tmr_recovery_init;
el2_mubi_t tmr_recovery_pending;
el2_mubi_t tmr_recovery_fault;
el2_mubi_t tmr_core_fault[3];

logic core_clk;
logic rst_l;
logic porst_l;

logic [7:0] rst_l_cmd;
logic rst_l_combined;
logic init_done;

logic [pt.PIC_TOTAL_INT:1]  extintsrc_req;
logic                       nmi_int;
logic                       timer_int;
logic                       soft_int;

logic                       mpc_reset_run_req;
logic                       debug_brkpt_status;

el2_mem_if el2_mem_export ();

`define VEER0 rvtop_wrapper.rvtop.tmr_complex.cores[0].veer
`define VEER `VEER0
`define VEER1 rvtop_wrapper.rvtop.tmr_complex.cores[1].veer
`define VEER2 rvtop_wrapper.rvtop.tmr_complex.cores[2].veer
`define DEC  `VEER.dec

`define TMR_COMPLEX rvtop_wrapper.rvtop.tmr_complex

logic [31:1] jtag_id;
assign jtag_id[31:28] = 4'b1;
assign jtag_id[27:12] = '0;
assign jtag_id[ 11:1] = 11'h45;

logic i_cpu_halt_req, o_cpu_halt_ack, o_cpu_halt_status;
logic i_cpu_run_req, o_cpu_run_ack;
logic mpc_debug_halt_req, mpc_debug_halt_ack;
logic mpc_debug_run_req, mpc_debug_run_ack;
logic o_debug_mode_status;

logic [31:0] trace_rv_i_insn_ip;
logic [31:0] trace_rv_i_address_ip;
logic        trace_rv_i_valid_ip;
logic        trace_rv_i_exception_ip;
logic [4:0]  trace_rv_i_ecause_ip;
logic        trace_rv_i_interrupt_ip;
logic [31:0] trace_rv_i_tval_ip;

logic jtag_tdo;
logic jtag_tck;
logic jtag_tms;
logic jtag_tdi;
logic jtag_trst_n;

logic dmi_core_enable;

assign i_cpu_halt_req      = '0;
assign i_cpu_run_req       = '0;
assign mpc_debug_halt_req  = '0;
assign mpc_debug_run_req   = '0;

assign dmi_core_enable     = ~o_cpu_halt_status;

el2_mubi_pkg::el2_mubi_t core_active_0;
el2_mubi_pkg::el2_mubi_t core_active_1;
el2_mubi_pkg::el2_mubi_t core_active_2;

int recovery_time_start, recovery_time_end, recovery_time_elapsed;

// ------------------------------------------------------------------
// CRG
// ------------------------------------------------------------------

initial $timeformat(-9, 0, " ns", 10);

initial core_clk = '0;
always #0.5 core_clk <= ~core_clk;

// The DMA bus clock has one cycle for each `dma_bus_clk_ratio` cycles of core_clk. The LSU bus always
// runs at the core clock. Therefore, programs must not access the ICCM over the bus with a ratio above 1.
int   dma_bus_clk_ratio = 1;
int   dma_bus_clk_cnt   = 0;
logic dma_bus_clk_en    = 1'b1;
wire  dma_bus_clk       = core_clk & dma_bus_clk_en;

initial void'($value$plusargs("dma_bus_clk_ratio=%d", dma_bus_clk_ratio));

always @(negedge core_clk) begin
  dma_bus_clk_en  <= dma_bus_clk_cnt == 0;
  dma_bus_clk_cnt <= dma_bus_clk_cnt + 1 < dma_bus_clk_ratio ? dma_bus_clk_cnt + 1 : 0;
end

initial begin
  init_done = 0;
// All signals are set to 0 by Verilator at the beginning of the simulation
// Ignore initial transitions to 1 of reset signals
`ifdef VERILATOR
  #1;
`endif
  wait (!porst_l | !rst_l_combined);
  wait (porst_l & rst_l_combined);
  init_done = 1;
end

initial begin
  porst_l =     '1;
  // Control reset ordering
  if ($test$plusargs("rst_l_before_dbg_rst_l")) begin
// All signals are set to 0 by Verilator at the beginning of the simulation
// Ignore initial transitions to 1 of reset signals
`ifdef VERILATOR
    #1;
`endif
    wait (!rst_l);
  end
  repeat (PRE_RESET_STATE_CLK_CNT) @(posedge core_clk);
  porst_l = '0;
  repeat (RESET_ASSERTED_CLK_CNT) @(posedge core_clk);
  porst_l = '1;
end

initial begin
  rst_l =     '1;
  // Control reset ordering
  if (!($test$plusargs("rst_l_before_dbg_rst_l"))) begin
// All signals are set to 0 by Verilator at the beginning of the simulation
// Ignore initial transitions to 1 of reset signals
`ifdef VERILATOR
    #1;
`endif
    wait (!porst_l);
  end
  repeat (PRE_RESET_STATE_CLK_CNT) @(posedge core_clk);
  rst_l = '0;
  repeat (RESET_ASSERTED_CLK_CNT) @(posedge core_clk);
  rst_l = '1;
end

assign rst_l_combined = rst_l & (&rst_l_cmd);

// Cycle counting
int     cycleCnt;
initial cycleCnt = '0;

int maxCycles;
initial begin
    maxCycles = 2_000_000;
    $value$plusargs("maxCycles=%d", maxCycles);
end

initial begin
    recovery_time_start = 0;
    recovery_time_end = 0;
    recovery_time_elapsed = 0;
end
always @(negedge core_clk) begin
  cycleCnt <= cycleCnt + 1;

  // timeout monitor
  if (cycleCnt == maxCycles) begin
      $display("Hit max cycle count (%0d) .. stopping", cycleCnt);
      $display("TEST_FAILED");
      `ifdef TB_SILENT_FAIL
          $finish;
      `else
          $fatal;
      `endif // TB_SILENT_FAIL
  end
end

// ------------------------------------------------------------------
// AHB logic
// ------------------------------------------------------------------
`ifdef RV_BUILD_AHB_LITE

logic                lmem_hsel;
logic [31:0]         lmem_haddr;
logic [2:0]          lmem_hburst;
logic                lmem_hmastlock;
logic [3:0]          lmem_hprot;
logic [2:0]          lmem_hsize;
logic [1:0]          lmem_htrans;
logic                lmem_hwrite;
logic                lmem_hreadyout;
logic                lmem_hreadyin;

logic [63:0]         lmem_hrdata;
logic [63:0]         lmem_hwdata;
logic                lmem_hready;
logic                lmem_hresp;

logic [31:0]         ic_haddr;
logic [2:0]          ic_hburst;
logic                ic_hmastlock;
logic [3:0]          ic_hprot;
logic [2:0]          ic_hsize;
logic [1:0]          ic_htrans;
logic                ic_hwrite;
logic [63:0]         ic_hrdata;
logic                ic_hready;
logic                ic_hresp;

logic [31:0]         lsu_haddr;
logic [2:0]          lsu_hburst;
logic                lsu_hmastlock;
logic [3:0]          lsu_hprot;
logic [2:0]          lsu_hsize;
logic [1:0]          lsu_htrans;
logic                lsu_hwrite;
logic [63:0]         lsu_hrdata;
logic [63:0]         lsu_hwdata;
logic                lsu_hready;
logic                lsu_hresp;

logic [31:0]         sb_haddr;
logic [2:0]          sb_hburst;
logic                sb_hmastlock;
logic [3:0]          sb_hprot;
logic [2:0]          sb_hsize;
logic [1:0]          sb_htrans;
logic                sb_hwrite;

logic [63:0]         sb_hrdata;
logic [63:0]         sb_hwdata;
logic                sb_hready;
logic                sb_hresp;

logic                dma_hsel;
logic [31:0]         dma_haddr;
logic [2:0]          dma_hburst;
logic                dma_hmastlock;
logic [3:0]          dma_hprot;
logic [2:0]          dma_hsize;
logic [1:0]          dma_htrans;
logic                dma_hwrite;
logic                dma_hreadyout;
logic                dma_hreadyin;

logic [63:0]         dma_hrdata;
logic [63:0]         dma_hwdata;
logic                dma_hready;
logic                dma_hresp;

logic                mux_hsel;
logic [31:0]         mux_haddr;
logic [2:0]          mux_hburst;
logic                mux_hmastlock;
logic [3:0]          mux_hprot;
logic [2:0]          mux_hsize;
logic [1:0]          mux_htrans;
logic                mux_hwrite;
logic                mux_hreadyout;
logic                mux_hreadyin;

logic [63:0]         mux_hrdata;
logic [63:0]         mux_hwdata;
logic                mux_hready;
logic                mux_hresp;

// SB and LSU AHB master mux
ahb_lite_2to1_mux #(
    .AHB_LITE_ADDR_WIDTH (32),
    .AHB_LITE_DATA_WIDTH (64),
    .AHB_NO_OPT(1) //Prevent address and data phase overlap between initiators

) u_sb_lsu_ahb_mux (

    .hclk                (core_clk),
    .hreset_n            (rst_l_combined),
    .force_bus_idle      (),

    // Initiator 0
    .hsel_i_0            (1'b1      ),
    .haddr_i_0           (lsu_haddr ),
    .hwdata_i_0          (lsu_hwdata),
    .hwrite_i_0          (lsu_hwrite),
    .htrans_i_0          (lsu_htrans),
    .hsize_i_0           (lsu_hsize ),
    .hready_i_0          (lsu_hready),
    .hresp_o_0           (lsu_hresp ),
    .hready_o_0          (lsu_hready),
    .hrdata_o_0          (lsu_hrdata),

    // Initiator 1
    .hsel_i_1            (1'b1      ),
    .haddr_i_1           (sb_haddr  ),
    .hwdata_i_1          (sb_hwdata ),
    .hwrite_i_1          (sb_hwrite ),
    .htrans_i_1          (sb_htrans ),
    .hsize_i_1           (sb_hsize  ),
    .hready_i_1          (sb_hready ),
    .hresp_o_1           (sb_hresp  ),
    .hready_o_1          (sb_hready ),
    .hrdata_o_1          (sb_hrdata ),

    // Responder
    .hsel_o              (mux_hsel),
    .haddr_o             (mux_haddr ),
    .hwdata_o            (mux_hwdata),
    .hwrite_o            (mux_hwrite),
    .htrans_o            (mux_htrans),
    .hsize_o             (mux_hsize ),
    .hready_o            (mux_hready),
    .hresp_i             (mux_hresp ),
    .hreadyout_i         (mux_hreadyout),
    .hrdata_i            (mux_hrdata)
);

// DMA AHB subordinate mux
ahb_lsu_dma_bridge #(.pt(pt)) bridge (
    .clk                 (core_clk),
    .reset_l             (rst_l_combined),

    .m_ahb_haddr         (mux_haddr[31:0]),
    .m_ahb_hburst        (mux_hburst),
    .m_ahb_hmastlock     (mux_hmastlock),
    .m_ahb_hprot         (mux_hprot[3:0]),
    .m_ahb_hsize         (mux_hsize[2:0]),
    .m_ahb_htrans        (mux_htrans[1:0]),
    .m_ahb_hwrite        (mux_hwrite),
    .m_ahb_hwdata        (mux_hwdata[63:0]),
    .m_ahb_hsel          (mux_hsel),
    .m_ahb_hreadyin      (mux_hready),
    .m_ahb_hrdata        (mux_hrdata[63:0]),
    .m_ahb_hreadyout     (mux_hreadyout),
    .m_ahb_hresp         (mux_hresp),

    .s0_ahb_hsel         (lmem_hsel),
    .s0_ahb_haddr        (lmem_haddr),
    .s0_ahb_hburst       (lmem_hburst),
    .s0_ahb_hmastlock    (lmem_hmastlock),
    .s0_ahb_hprot        (lmem_hprot),
    .s0_ahb_hsize        (lmem_hsize),
    .s0_ahb_htrans       (lmem_htrans),
    .s0_ahb_hwrite       (lmem_hwrite),
    .s0_ahb_hwdata       (lmem_hwdata),
    .s0_ahb_hrdata       (lmem_hrdata),
    .s0_ahb_hready       (lmem_hready_out),
    .s0_ahb_hresp        (lmem_hresp),

    .s1_ahb_hsel         (dma_hsel),
    .s1_ahb_haddr        (dma_haddr),
    .s1_ahb_hburst       (dma_hburst),
    .s1_ahb_hmastlock    (dma_hmastlock),
    .s1_ahb_hprot        (dma_hprot),
    .s1_ahb_hsize        (dma_hsize),
    .s1_ahb_htrans       (dma_htrans),
    .s1_ahb_hwrite       (dma_hwrite),
    .s1_ahb_hwdata       (dma_hwdata),
    .s1_ahb_hrdata       (dma_hrdata),
    .s1_ahb_hready       (dma_hready_out),
    .s1_ahb_hresp        (dma_hresp)
);

ahb_sif imem (

    // Inputs
    .HCLK      (core_clk),
    .HRESETn   (rst_l_combined),

    .HSEL      (1'b1),
    .HADDR     (ic_haddr),
    .HBURST    (ic_hburst),
    .HPROT     (ic_hprot),
    .HWRITE    (ic_hwrite),
    .HWDATA    (64'h0),
    .HTRANS    (ic_htrans),
    .HSIZE     (ic_hsize),
    .HREADY    (ic_hready),

    // Outputs
    .HREADYOUT (ic_hready),
    .HRESP     (ic_hresp),
    .HRDATA    (ic_hrdata[63:0])
);

ahb_sif #(
    .MAX_DELAY(1),
    .MIN_DELAY(1)

) lmem (

    // Inputs
    .HCLK      (core_clk),
    .HRESETn   (rst_l_combined),

    .HSEL      (lmem_hsel),
    .HADDR     (lmem_haddr),
    .HBURST    (lmem_hburst),
    .HPROT     (lmem_hprot),
    .HWRITE    (lmem_hwrite),
    .HWDATA    (lmem_hwdata),
    .HTRANS    (lmem_htrans),
    .HSIZE     (lmem_hsize),
    .HREADY    (lmem_hready_out),

    // Outputs
    .HREADYOUT (lmem_hready_out),
    .HRESP     (lmem_hresp),
    .HRDATA    (lmem_hrdata)
);

`endif // RV_BUILD_AHB_LITE

// ------------------------------------------------------------------
// AXI logic
// ------------------------------------------------------------------
`ifdef RV_BUILD_AXI4

parameter int RV_MUX_BUS_TAG = (`RV_LSU_BUS_TAG > `RV_SB_BUS_TAG ? `RV_LSU_BUS_TAG : `RV_SB_BUS_TAG) + 1;

//-------------------------- LSU AXI signals--------------------------
// AXI Write Channels
wire                        lsu_axi_awvalid;
wire                        lsu_axi_awready;
wire [`RV_LSU_BUS_TAG-1:0]  lsu_axi_awid;
wire [31:0]                 lsu_axi_awaddr;
wire [3:0]                  lsu_axi_awregion;
wire [7:0]                  lsu_axi_awlen;
wire [2:0]                  lsu_axi_awsize;
wire [1:0]                  lsu_axi_awburst;
wire                        lsu_axi_awlock;
wire [3:0]                  lsu_axi_awcache;
wire [2:0]                  lsu_axi_awprot;
wire [3:0]                  lsu_axi_awqos;

wire                        lsu_axi_wvalid;
wire                        lsu_axi_wready;
wire [63:0]                 lsu_axi_wdata;
wire [7:0]                  lsu_axi_wstrb;
wire                        lsu_axi_wlast;

wire                        lsu_axi_bvalid;
wire                        lsu_axi_bready;
wire [1:0]                  lsu_axi_bresp;
wire [`RV_LSU_BUS_TAG-1:0]  lsu_axi_bid;

// AXI Read Channels
wire                        lsu_axi_arvalid;
wire                        lsu_axi_arready;
wire [`RV_LSU_BUS_TAG-1:0]  lsu_axi_arid;
wire [31:0]                 lsu_axi_araddr;
wire [3:0]                  lsu_axi_arregion;
wire [7:0]                  lsu_axi_arlen;
wire [2:0]                  lsu_axi_arsize;
wire [1:0]                  lsu_axi_arburst;
wire                        lsu_axi_arlock;
wire [3:0]                  lsu_axi_arcache;
wire [2:0]                  lsu_axi_arprot;
wire [3:0]                  lsu_axi_arqos;

wire                        lsu_axi_rvalid;
wire                        lsu_axi_rready;
wire [`RV_LSU_BUS_TAG-1:0]  lsu_axi_rid;
wire [63:0]                 lsu_axi_rdata;
wire [1:0]                  lsu_axi_rresp;
wire                        lsu_axi_rlast;
wire                        lsu_axi_awuser;
wire                        lsu_axi_wuser;
wire                        lsu_axi_buser;
wire                        lsu_axi_aruser;
wire                        lsu_axi_ruser;

//-------------------------- IFU AXI signals--------------------------
// AXI Write Channels
wire                        ifu_axi_awvalid;
wire                        ifu_axi_awready;
wire [`RV_IFU_BUS_TAG-1:0]  ifu_axi_awid;
wire [31:0]                 ifu_axi_awaddr;
wire [3:0]                  ifu_axi_awregion;
wire [7:0]                  ifu_axi_awlen;
wire [2:0]                  ifu_axi_awsize;
wire [1:0]                  ifu_axi_awburst;
wire                        ifu_axi_awlock;
wire [3:0]                  ifu_axi_awcache;
wire [2:0]                  ifu_axi_awprot;
wire [3:0]                  ifu_axi_awqos;

wire                        ifu_axi_wvalid;
wire                        ifu_axi_wready;
wire [63:0]                 ifu_axi_wdata;
wire [7:0]                  ifu_axi_wstrb;
wire                        ifu_axi_wlast;

wire                        ifu_axi_bvalid;
wire                        ifu_axi_bready;
wire [1:0]                  ifu_axi_bresp;
wire [`RV_IFU_BUS_TAG-1:0]  ifu_axi_bid;

// AXI Read Channels
wire                        ifu_axi_arvalid;
wire                        ifu_axi_arready;
wire [`RV_IFU_BUS_TAG-1:0]  ifu_axi_arid;
wire [31:0]                 ifu_axi_araddr;
wire [3:0]                  ifu_axi_arregion;
wire [7:0]                  ifu_axi_arlen;
wire [2:0]                  ifu_axi_arsize;
wire [1:0]                  ifu_axi_arburst;
wire                        ifu_axi_arlock;
wire [3:0]                  ifu_axi_arcache;
wire [2:0]                  ifu_axi_arprot;
wire [3:0]                  ifu_axi_arqos;

wire                        ifu_axi_rvalid;
wire                        ifu_axi_rready;
wire [`RV_IFU_BUS_TAG-1:0]  ifu_axi_rid;
wire [63:0]                 ifu_axi_rdata;
wire [1:0]                  ifu_axi_rresp;
wire                        ifu_axi_rlast;

//-------------------------- SB AXI signals--------------------------
// AXI Write Channels
wire                        sb_axi_awvalid;
wire                        sb_axi_awready;
wire [`RV_SB_BUS_TAG-1:0]   sb_axi_awid;
wire [31:0]                 sb_axi_awaddr;
wire [3:0]                  sb_axi_awregion;
wire [7:0]                  sb_axi_awlen;
wire [2:0]                  sb_axi_awsize;
wire [1:0]                  sb_axi_awburst;
wire                        sb_axi_awlock;
wire [3:0]                  sb_axi_awcache;
wire [2:0]                  sb_axi_awprot;
wire [3:0]                  sb_axi_awqos;

wire                        sb_axi_wvalid;
wire                        sb_axi_wready;
wire [63:0]                 sb_axi_wdata;
wire [7:0]                  sb_axi_wstrb;
wire                        sb_axi_wlast;

wire                        sb_axi_bvalid;
wire                        sb_axi_bready;
wire [1:0]                  sb_axi_bresp;
wire [`RV_SB_BUS_TAG-1:0]   sb_axi_bid;

// AXI Read Channels
wire                        sb_axi_arvalid;
wire                        sb_axi_arready;
wire [`RV_SB_BUS_TAG-1:0]   sb_axi_arid;
wire [31:0]                 sb_axi_araddr;
wire [3:0]                  sb_axi_arregion;
wire [7:0]                  sb_axi_arlen;
wire [2:0]                  sb_axi_arsize;
wire [1:0]                  sb_axi_arburst;
wire                        sb_axi_arlock;
wire [3:0]                  sb_axi_arcache;
wire [2:0]                  sb_axi_arprot;
wire [3:0]                  sb_axi_arqos;

wire                        sb_axi_rvalid;
wire                        sb_axi_rready;
wire [`RV_SB_BUS_TAG-1:0]   sb_axi_rid;
wire [63:0]                 sb_axi_rdata;
wire [1:0]                  sb_axi_rresp;
wire                        sb_axi_rlast;
wire                        sb_axi_awuser;
wire                        sb_axi_wuser;
wire                        sb_axi_buser;
wire                        sb_axi_aruser;
wire                        sb_axi_ruser;

//-------------------------- DMA AXI signals--------------------------
// AXI Write Channels
wire                        dma_axi_awvalid;
wire                        dma_axi_awready;
wire [`RV_DMA_BUS_TAG-1:0]  dma_axi_awid;
wire [31:0]                 dma_axi_awaddr;
wire [3:0]                  dma_axi_awregion;
wire [7:0]                  dma_axi_awlen;
wire [2:0]                  dma_axi_awsize;
wire [1:0]                  dma_axi_awburst;
wire                        dma_axi_awlock;
wire [3:0]                  dma_axi_awcache;
wire [2:0]                  dma_axi_awprot;
wire [3:0]                  dma_axi_awqos;

wire                        dma_axi_wvalid;
wire                        dma_axi_wready;
wire [63:0]                 dma_axi_wdata;
wire [7:0]                  dma_axi_wstrb;
wire                        dma_axi_wlast;

wire                        dma_axi_bvalid;
wire                        dma_axi_bready;
wire [1:0]                  dma_axi_bresp;
wire [`RV_DMA_BUS_TAG-1:0]  dma_axi_bid;

// AXI Read Channels
wire                        dma_axi_arvalid;
wire                        dma_axi_arready;
wire [`RV_DMA_BUS_TAG-1:0]  dma_axi_arid;
wire [31:0]                 dma_axi_araddr;
wire [3:0]                  dma_axi_arregion;
wire [7:0]                  dma_axi_arlen;
wire [2:0]                  dma_axi_arsize;
wire [1:0]                  dma_axi_arburst;
wire                        dma_axi_arlock;
wire [3:0]                  dma_axi_arcache;
wire [2:0]                  dma_axi_arprot;
wire [3:0]                  dma_axi_arqos;

wire                        dma_axi_rvalid;
wire                        dma_axi_rready;
wire [`RV_DMA_BUS_TAG-1:0]  dma_axi_rid;
wire [63:0]                 dma_axi_rdata;
wire [1:0]                  dma_axi_rresp;
wire                        dma_axi_rlast;
wire                        dma_axi_awuser;
wire                        dma_axi_wuser;
wire                        dma_axi_buser;
wire                        dma_axi_aruser;
wire                        dma_axi_ruser;

//-------------------------- Intermediate AXI signals--------------------------

wire                        lmem_axi_awvalid;
wire                        lmem_axi_awready;
wire [RV_MUX_BUS_TAG:0]     lmem_axi_awid;
wire [31:0]                 lmem_axi_awaddr;
wire [3:0]                  lmem_axi_awregion;
wire [7:0]                  lmem_axi_awlen;
wire [2:0]                  lmem_axi_awsize;
wire [1:0]                  lmem_axi_awburst;
wire                        lmem_axi_awlock;
wire [3:0]                  lmem_axi_awcache;
wire [2:0]                  lmem_axi_awprot;
wire [3:0]                  lmem_axi_awqos;

wire                        lmem_axi_wvalid;
wire                        lmem_axi_wready;
wire [63:0]                 lmem_axi_wdata;
wire [7:0]                  lmem_axi_wstrb;
wire                        lmem_axi_wlast;

wire                        lmem_axi_bvalid;
wire                        lmem_axi_bready;
wire [1:0]                  lmem_axi_bresp;
wire [RV_MUX_BUS_TAG:0]     lmem_axi_bid;

wire                        lmem_axi_arvalid;
wire                        lmem_axi_arready;
wire [RV_MUX_BUS_TAG:0]     lmem_axi_arid;
wire [31:0]                 lmem_axi_araddr;
wire [3:0]                  lmem_axi_arregion;
wire [7:0]                  lmem_axi_arlen;
wire [2:0]                  lmem_axi_arsize;
wire [1:0]                  lmem_axi_arburst;
wire                        lmem_axi_arlock;
wire [3:0]                  lmem_axi_arcache;
wire [2:0]                  lmem_axi_arprot;
wire [3:0]                  lmem_axi_arqos;

wire                        lmem_axi_rvalid;
wire                        lmem_axi_rready;
wire [RV_MUX_BUS_TAG:0]     lmem_axi_rid;
wire [63:0]                 lmem_axi_rdata;
wire [1:0]                  lmem_axi_rresp;
wire                        lmem_axi_rlast;
wire                        lmem_axi_awuser;
wire                        lmem_axi_wuser;
wire                        lmem_axi_buser;
wire                        lmem_axi_aruser;
wire                        lmem_axi_ruser;

// DMA bridge AXI
wire                        br_axi_awvalid;
wire                        br_axi_awready;
wire [RV_MUX_BUS_TAG:0]     br_axi_awid;
wire [31:0]                 br_axi_awaddr;
wire [3:0]                  br_axi_awregion;
wire [7:0]                  br_axi_awlen;
wire [2:0]                  br_axi_awsize;
wire [1:0]                  br_axi_awburst;
wire                        br_axi_awlock;
wire [3:0]                  br_axi_awcache;
wire [2:0]                  br_axi_awprot;
wire [3:0]                  br_axi_awqos;

wire                        br_axi_wvalid;
wire                        br_axi_wready;
wire [63:0]                 br_axi_wdata;
wire [7:0]                  br_axi_wstrb;
wire                        br_axi_wlast;

wire                        br_axi_bvalid;
wire                        br_axi_bready;
wire [1:0]                  br_axi_bresp;
wire [RV_MUX_BUS_TAG:0]     br_axi_bid;

wire                        br_axi_arvalid;
wire                        br_axi_arready;
wire [RV_MUX_BUS_TAG:0]     br_axi_arid;
wire [31:0]                 br_axi_araddr;
wire [3:0]                  br_axi_arregion;
wire [7:0]                  br_axi_arlen;
wire [2:0]                  br_axi_arsize;
wire [1:0]                  br_axi_arburst;
wire                        br_axi_arlock;
wire [3:0]                  br_axi_arcache;
wire [2:0]                  br_axi_arprot;
wire [3:0]                  br_axi_arqos;

wire                        br_axi_rvalid;
wire                        br_axi_rready;
wire [RV_MUX_BUS_TAG:0]     br_axi_rid;
wire [63:0]                 br_axi_rdata;
wire [1:0]                  br_axi_rresp;
wire                        br_axi_rlast;
wire                        br_axi_awuser;
wire                        br_axi_wuser;
wire                        br_axi_buser;
wire                        br_axi_aruser;
wire                        br_axi_ruser;

// AXI injector
wire                        inj_axi_awvalid;
wire                        inj_axi_awready;
wire [RV_MUX_BUS_TAG:0]     inj_axi_awid;
wire [31:0]                 inj_axi_awaddr;
wire [3:0]                  inj_axi_awregion;
wire [7:0]                  inj_axi_awlen;
wire [2:0]                  inj_axi_awsize;
wire [1:0]                  inj_axi_awburst;
wire                        inj_axi_awlock;
wire [3:0]                  inj_axi_awcache;
wire [2:0]                  inj_axi_awprot;
wire [3:0]                  inj_axi_awqos;

wire                        inj_axi_wvalid;
wire                        inj_axi_wready;
wire [63:0]                 inj_axi_wdata;
wire [7:0]                  inj_axi_wstrb;
wire                        inj_axi_wlast;

wire                        inj_axi_bvalid;
wire                        inj_axi_bready;
wire [1:0]                  inj_axi_bresp;
wire [RV_MUX_BUS_TAG:0]     inj_axi_bid;

wire                        inj_axi_arvalid;
wire                        inj_axi_arready;
wire [RV_MUX_BUS_TAG:0]     inj_axi_arid;
wire [31:0]                 inj_axi_araddr;
wire [3:0]                  inj_axi_arregion;
wire [7:0]                  inj_axi_arlen;
wire [2:0]                  inj_axi_arsize;
wire [1:0]                  inj_axi_arburst;
wire                        inj_axi_arlock;
wire [3:0]                  inj_axi_arcache;
wire [2:0]                  inj_axi_arprot;
wire [3:0]                  inj_axi_arqos;

wire                        inj_axi_rvalid;
wire                        inj_axi_rready;
wire [RV_MUX_BUS_TAG:0]     inj_axi_rid;
wire [63:0]                 inj_axi_rdata;
wire [1:0]                  inj_axi_rresp;
wire                        inj_axi_rlast;
wire                        inj_axi_awuser;
wire                        inj_axi_wuser;
wire                        inj_axi_buser;
wire                        inj_axi_aruser;
wire                        inj_axi_ruser;

wire                        mux_axi_awvalid;
wire                        mux_axi_awready;
wire [RV_MUX_BUS_TAG-1:0]   mux_axi_awid;
wire [31:0]                 mux_axi_awaddr;
wire [3:0]                  mux_axi_awregion;
wire [7:0]                  mux_axi_awlen;
wire [2:0]                  mux_axi_awsize;
wire [1:0]                  mux_axi_awburst;
wire                        mux_axi_awlock;
wire [3:0]                  mux_axi_awcache;
wire [2:0]                  mux_axi_awprot;
wire [3:0]                  mux_axi_awqos;

wire                        mux_axi_wvalid;
wire                        mux_axi_wready;
wire [63:0]                 mux_axi_wdata;
wire [7:0]                  mux_axi_wstrb;
wire                        mux_axi_wlast;

wire                        mux_axi_bvalid;
wire                        mux_axi_bready;
wire [1:0]                  mux_axi_bresp;
wire [RV_MUX_BUS_TAG-1:0]   mux_axi_bid;

// AXI Read Channels
wire                        mux_axi_arvalid;
wire                        mux_axi_arready;
wire [RV_MUX_BUS_TAG-1:0]   mux_axi_arid;
wire [31:0]                 mux_axi_araddr;
wire [3:0]                  mux_axi_arregion;
wire [7:0]                  mux_axi_arlen;
wire [2:0]                  mux_axi_arsize;
wire [1:0]                  mux_axi_arburst;
wire                        mux_axi_arlock;
wire [3:0]                  mux_axi_arcache;
wire [2:0]                  mux_axi_arprot;
wire [3:0]                  mux_axi_arqos;

wire                        mux_axi_rvalid;
wire                        mux_axi_rready;
wire [RV_MUX_BUS_TAG-1:0]   mux_axi_rid;
wire [63:0]                 mux_axi_rdata;
wire [1:0]                  mux_axi_rresp;
wire                        mux_axi_rlast;
wire                        mux_axi_awuser;
wire                        mux_axi_wuser;
wire                        mux_axi_buser;
wire                        mux_axi_aruser;
wire                        mux_axi_ruser;

// 2to1 crossbar for the LSU DMA bridge to allow injecting AXI transactions
// from a test module.
axi_crossbar_wrap_2x1 #(
  .ADDR_WIDTH     (32),
  .DATA_WIDTH     (64),
  .S_ID_WIDTH     (RV_MUX_BUS_TAG),
  .M00_ADDR_WIDTH (32)

) u_axi_dma_bridge_crossbar (

  .clk(dma_bus_clk),
  .rst(!rst_l_combined),

  // DMA bridge
  .s00_axi_arvalid   (br_axi_arvalid),
  .s00_axi_arready   (br_axi_arready),
  .s00_axi_araddr    (br_axi_araddr),
  .s00_axi_arid      (br_axi_arid),
  .s00_axi_arlen     (br_axi_arlen),
  .s00_axi_arburst   (br_axi_arburst),
  .s00_axi_arsize    (br_axi_arsize),

  .s00_axi_rvalid    (br_axi_rvalid),
  .s00_axi_rready    (br_axi_rready),
  .s00_axi_rdata     (br_axi_rdata),
  .s00_axi_rresp     (br_axi_rresp),
  .s00_axi_rid       (br_axi_rid),
  .s00_axi_rlast     (br_axi_rlast),

  .s00_axi_awvalid   (br_axi_awvalid),
  .s00_axi_awready   (br_axi_awready),
  .s00_axi_awaddr    (br_axi_awaddr),
  .s00_axi_awid      (br_axi_awid),
  .s00_axi_awlen     (br_axi_awlen),
  .s00_axi_awburst   (br_axi_awburst),
  .s00_axi_awlock    (br_axi_awlock),
  .s00_axi_awcache   (br_axi_awcache),
  .s00_axi_awprot    (br_axi_awprot),
  .s00_axi_awqos     (br_axi_awqos),
  .s00_axi_awuser    (br_axi_awuser),
  .s00_axi_wlast     (br_axi_wlast),
  .s00_axi_wuser     (br_axi_wuser),
  .s00_axi_buser     (br_axi_buser),
  .s00_axi_arlock    (br_axi_arlock),
  .s00_axi_arcache   (br_axi_arcache),
  .s00_axi_arprot    (br_axi_arprot),
  .s00_axi_arqos     (br_axi_arqos),
  .s00_axi_aruser    (br_axi_aruser),
  .s00_axi_ruser     (br_axi_ruser),
  .s00_axi_awsize    (br_axi_awsize),

  .s00_axi_wdata     (br_axi_wdata),
  .s00_axi_wstrb     (br_axi_wstrb),
  .s00_axi_wvalid    (br_axi_wvalid),
  .s00_axi_wready    (br_axi_wready),

  .s00_axi_bvalid    (br_axi_bvalid),
  .s00_axi_bready    (br_axi_bready),
  .s00_axi_bresp     (br_axi_bresp),
  .s00_axi_bid       (br_axi_bid),

  // AXI DMA injector
  .s01_axi_arvalid   (inj_axi_arvalid),
  .s01_axi_arready   (inj_axi_arready),
  .s01_axi_araddr    (inj_axi_araddr),
  .s01_axi_arid      (inj_axi_arid),
  .s01_axi_arlen     (inj_axi_arlen),
  .s01_axi_arburst   (inj_axi_arburst),
  .s01_axi_arsize    (inj_axi_arsize),

  .s01_axi_rvalid    (inj_axi_rvalid),
  .s01_axi_rready    (inj_axi_rready),
  .s01_axi_rdata     (inj_axi_rdata),
  .s01_axi_rresp     (inj_axi_rresp),
  .s01_axi_rid       (inj_axi_rid),
  .s01_axi_rlast     (inj_axi_rlast),

  .s01_axi_awvalid   (inj_axi_awvalid),
  .s01_axi_awready   (inj_axi_awready),
  .s01_axi_awaddr    (inj_axi_awaddr),
  .s01_axi_awid      (inj_axi_awid),
  .s01_axi_awlen     (inj_axi_awlen),
  .s01_axi_awburst   (inj_axi_awburst),
  .s01_axi_awlock    (inj_axi_awlock),
  .s01_axi_awcache   (inj_axi_awcache),
  .s01_axi_awprot    (inj_axi_awprot),
  .s01_axi_awqos     (inj_axi_awqos),
  .s01_axi_awuser    (inj_axi_awuser),
  .s01_axi_wlast     (inj_axi_wlast),
  .s01_axi_wuser     (inj_axi_wuser),
  .s01_axi_buser     (inj_axi_buser),
  .s01_axi_arlock    (inj_axi_arlock),
  .s01_axi_arcache   (inj_axi_arcache),
  .s01_axi_arprot    (inj_axi_arprot),
  .s01_axi_arqos     (inj_axi_arqos),
  .s01_axi_aruser    (inj_axi_aruser),
  .s01_axi_ruser     (inj_axi_ruser),
  .s01_axi_awsize    (inj_axi_awsize),

  .s01_axi_wdata     (inj_axi_wdata),
  .s01_axi_wstrb     (inj_axi_wstrb),
  .s01_axi_wvalid    (inj_axi_wvalid),
  .s01_axi_wready    (inj_axi_wready),

  .s01_axi_bvalid    (inj_axi_bvalid),
  .s01_axi_bready    (inj_axi_bready),
  .s01_axi_bresp     (inj_axi_bresp),
  .s01_axi_bid       (inj_axi_bid),

  // To VeeR DMA port
  .m00_axi_arvalid   (dma_axi_arvalid),
  .m00_axi_arready   (dma_axi_arready),
  .m00_axi_araddr    (dma_axi_araddr),
  .m00_axi_arid      (dma_axi_arid),
  .m00_axi_arlen     (dma_axi_arlen),
  .m00_axi_arburst   (dma_axi_arburst),
  .m00_axi_arsize    (dma_axi_arsize),

  .m00_axi_rvalid    (dma_axi_rvalid),
  .m00_axi_rready    (dma_axi_rready),
  .m00_axi_rdata     (dma_axi_rdata),
  .m00_axi_rresp     (dma_axi_rresp),
  .m00_axi_rid       (dma_axi_rid),
  .m00_axi_rlast     (dma_axi_rlast),

  .m00_axi_awvalid   (dma_axi_awvalid),
  .m00_axi_awready   (dma_axi_awready),
  .m00_axi_awaddr    (dma_axi_awaddr),
  .m00_axi_awid      (dma_axi_awid),
  .m00_axi_awlen     (dma_axi_awlen),
  .m00_axi_awburst   (dma_axi_awburst),
  .m00_axi_awlock    (dma_axi_awlock),
  .m00_axi_awcache   (dma_axi_awcache),
  .m00_axi_awprot    (dma_axi_awprot),
  .m00_axi_awqos     (dma_axi_awqos),
  .m00_axi_awuser    (dma_axi_awuser),
  .m00_axi_wlast     (dma_axi_wlast),
  .m00_axi_wuser     (dma_axi_wuser),
  .m00_axi_buser     (dma_axi_buser),
  .m00_axi_arlock    (dma_axi_arlock),
  .m00_axi_arcache   (dma_axi_arcache),
  .m00_axi_arprot    (dma_axi_arprot),
  .m00_axi_arqos     (dma_axi_arqos),
  .m00_axi_aruser    (dma_axi_aruser),
  .m00_axi_ruser     (dma_axi_ruser),
  .m00_axi_awsize    (dma_axi_awsize),

  .m00_axi_wdata     (dma_axi_wdata),
  .m00_axi_wstrb     (dma_axi_wstrb),
  .m00_axi_wvalid    (dma_axi_wvalid),
  .m00_axi_wready    (dma_axi_wready),

  .m00_axi_bvalid    (dma_axi_bvalid),
  .m00_axi_bready    (dma_axi_bready),
  .m00_axi_bresp     (dma_axi_bresp),
  .m00_axi_bid       (dma_axi_bid),
  .m00_axi_awregion  (dma_axi_awregion),
  .m00_axi_arregion  (dma_axi_arregion)
);

// 2to1 crossbar for routing LSB -> DMA bridge and SB -> DMA bridge so that
// access is possible from both buses.
axi_crossbar_wrap_2x1 #(
    .ADDR_WIDTH     (32),
    .DATA_WIDTH     (64),
    .S_ID_WIDTH     (RV_MUX_BUS_TAG - 1),
    .M00_ADDR_WIDTH (32)

) u_axi_crossbar (

  .clk              (core_clk),
  .rst              (!rst_l_combined),

  // LSU
  .s00_axi_arvalid  (lsu_axi_arvalid),
  .s00_axi_arready  (lsu_axi_arready),
  .s00_axi_araddr   (lsu_axi_araddr),
  .s00_axi_arid     (lsu_axi_arid),
  .s00_axi_arlen    (lsu_axi_arlen),
  .s00_axi_arburst  (lsu_axi_arburst),
  .s00_axi_arsize   (lsu_axi_arsize),

  .s00_axi_rvalid   (lsu_axi_rvalid),
  .s00_axi_rready   (lsu_axi_rready),
  .s00_axi_rdata    (lsu_axi_rdata),
  .s00_axi_rresp    (lsu_axi_rresp),
  .s00_axi_rid      (lsu_axi_rid),
  .s00_axi_rlast    (lsu_axi_rlast),

  .s00_axi_awvalid  (lsu_axi_awvalid),
  .s00_axi_awready  (lsu_axi_awready),
  .s00_axi_awaddr   (lsu_axi_awaddr),
  .s00_axi_awid     (lsu_axi_awid),
  .s00_axi_awlen    (lsu_axi_awlen),
  .s00_axi_awburst  (lsu_axi_awburst),
  .s00_axi_awlock   (lsu_axi_awlock),
  .s00_axi_awcache  (lsu_axi_awcache),
  .s00_axi_awprot   (lsu_axi_awprot),
  .s00_axi_awqos    (lsu_axi_awqos),
  .s00_axi_awuser   (lsu_axi_awuser),
  .s00_axi_wlast    (lsu_axi_wlast),
  .s00_axi_wuser    (lsu_axi_wuser),
  .s00_axi_buser    (lsu_axi_buser),
  .s00_axi_arlock   (lsu_axi_arlock),
  .s00_axi_arcache  (lsu_axi_arcache),
  .s00_axi_arprot   (lsu_axi_arprot),
  .s00_axi_arqos    (lsu_axi_arqos),
  .s00_axi_aruser   (lsu_axi_aruser),
  .s00_axi_ruser    (lsu_axi_ruser),
  .s00_axi_awsize   (lsu_axi_awsize),

  .s00_axi_wdata    (lsu_axi_wdata),
  .s00_axi_wstrb    (lsu_axi_wstrb),
  .s00_axi_wvalid   (lsu_axi_wvalid),
  .s00_axi_wready   (lsu_axi_wready),

  .s00_axi_bvalid   (lsu_axi_bvalid),
  .s00_axi_bready   (lsu_axi_bready),
  .s00_axi_bresp    (lsu_axi_bresp),
  .s00_axi_bid      (lsu_axi_bid),

  // SB
  .s01_axi_arvalid  (sb_axi_arvalid),
  .s01_axi_arready  (sb_axi_arready),
  .s01_axi_araddr   (sb_axi_araddr),
  .s01_axi_arid     (sb_axi_arid),
  .s01_axi_arlen    (sb_axi_arlen),
  .s01_axi_arburst  (sb_axi_arburst),
  .s01_axi_arsize   (sb_axi_arsize),

  .s01_axi_rvalid   (sb_axi_rvalid),
  .s01_axi_rready   (sb_axi_rready),
  .s01_axi_rdata    (sb_axi_rdata),
  .s01_axi_rresp    (sb_axi_rresp),
  .s01_axi_rid      (sb_axi_rid),
  .s01_axi_rlast    (sb_axi_rlast),

  .s01_axi_awvalid  (sb_axi_awvalid),
  .s01_axi_awready  (sb_axi_awready),
  .s01_axi_awaddr   (sb_axi_awaddr),
  .s01_axi_awid     (sb_axi_awid),
  .s01_axi_awlen    (sb_axi_awlen),
  .s01_axi_awburst  (sb_axi_awburst),
  .s01_axi_awlock   (sb_axi_awlock),
  .s01_axi_awcache  (sb_axi_awcache),
  .s01_axi_awprot   (sb_axi_awprot),
  .s01_axi_awqos    (sb_axi_awqos),
  .s01_axi_awuser   (sb_axi_awuser),
  .s01_axi_wlast    (sb_axi_wlast),
  .s01_axi_wuser    (sb_axi_wuser),
  .s01_axi_buser    (sb_axi_buser),
  .s01_axi_arlock   (sb_axi_arlock),
  .s01_axi_arcache  (sb_axi_arcache),
  .s01_axi_arprot   (sb_axi_arprot),
  .s01_axi_arqos    (sb_axi_arqos),
  .s01_axi_aruser   (sb_axi_aruser),
  .s01_axi_ruser    (sb_axi_ruser),
  .s01_axi_awsize   (sb_axi_awsize),

  .s01_axi_wdata    (sb_axi_wdata),
  .s01_axi_wstrb    (sb_axi_wstrb),
  .s01_axi_wvalid   (sb_axi_wvalid),
  .s01_axi_wready   (sb_axi_wready),

  .s01_axi_bvalid   (sb_axi_bvalid),
  .s01_axi_bready   (sb_axi_bready),
  .s01_axi_bresp    (sb_axi_bresp),
  .s01_axi_bid      (sb_axi_bid),

  // Output
  .m00_axi_arvalid  (mux_axi_arvalid),
  .m00_axi_arready  (mux_axi_arready),
  .m00_axi_araddr   (mux_axi_araddr),
  .m00_axi_arid     (mux_axi_arid),
  .m00_axi_arlen    (mux_axi_arlen),
  .m00_axi_arburst  (mux_axi_arburst),
  .m00_axi_arsize   (mux_axi_arsize),

  .m00_axi_rvalid   (mux_axi_rvalid),
  .m00_axi_rready   (mux_axi_rready),
  .m00_axi_rdata    (mux_axi_rdata),
  .m00_axi_rresp    (mux_axi_rresp),
  .m00_axi_rid      (mux_axi_rid),
  .m00_axi_rlast    (mux_axi_rlast),

  .m00_axi_awvalid  (mux_axi_awvalid),
  .m00_axi_awready  (mux_axi_awready),
  .m00_axi_awaddr   (mux_axi_awaddr),
  .m00_axi_awid     (mux_axi_awid),
  .m00_axi_awlen    (mux_axi_awlen),
  .m00_axi_awburst  (mux_axi_awburst),
  .m00_axi_awlock   (mux_axi_awlock),
  .m00_axi_awcache  (mux_axi_awcache),
  .m00_axi_awprot   (mux_axi_awprot),
  .m00_axi_awqos    (mux_axi_awqos),
  .m00_axi_awuser   (mux_axi_awuser),
  .m00_axi_wlast    (mux_axi_wlast),
  .m00_axi_wuser    (mux_axi_wuser),
  .m00_axi_buser    (mux_axi_buser),
  .m00_axi_arlock   (mux_axi_arlock),
  .m00_axi_arcache  (mux_axi_arcache),
  .m00_axi_arprot   (mux_axi_arprot),
  .m00_axi_arqos    (mux_axi_arqos),
  .m00_axi_aruser   (mux_axi_aruser),
  .m00_axi_ruser    (mux_axi_ruser),
  .m00_axi_awsize   (mux_axi_awsize),

  .m00_axi_wdata    (mux_axi_wdata),
  .m00_axi_wstrb    (mux_axi_wstrb),
  .m00_axi_wvalid   (mux_axi_wvalid),
  .m00_axi_wready   (mux_axi_wready),

  .m00_axi_bvalid   (mux_axi_bvalid),
  .m00_axi_bready   (mux_axi_bready),
  .m00_axi_bresp    (mux_axi_bresp),
  .m00_axi_bid      (mux_axi_bid),
  .m00_axi_awregion (mux_axi_awregion),
  .m00_axi_arregion (mux_axi_arregion)
);

// AXI DMA Bridge
axi_lsu_dma_bridge # (RV_MUX_BUS_TAG, RV_MUX_BUS_TAG) bridge (
  .clk        (core_clk),
  .reset_l    (rst_l_combined),

  .m_arvalid  (mux_axi_arvalid),
  .m_arid     (mux_axi_arid),
  .m_araddr   (mux_axi_araddr),
  .m_arready  (mux_axi_arready),

  .m_rvalid   (mux_axi_rvalid),
  .m_rready   (mux_axi_rready),
  .m_rdata    (mux_axi_rdata),
  .m_rid      (mux_axi_rid),
  .m_rresp    (mux_axi_rresp),
  .m_rlast    (mux_axi_rlast),

  .m_awvalid  (mux_axi_awvalid),
  .m_awid     (mux_axi_awid),
  .m_awaddr   (mux_axi_awaddr),
  .m_awready  (mux_axi_awready),

  .m_wvalid   (mux_axi_wvalid),
  .m_wready   (mux_axi_wready),

  .m_bresp    (mux_axi_bresp),
  .m_bvalid   (mux_axi_bvalid),
  .m_bid      (mux_axi_bid),
  .m_bready   (mux_axi_bready),


  .s0_arvalid (lmem_axi_arvalid),
  .s0_arready (lmem_axi_arready),

  .s0_rvalid  (lmem_axi_rvalid),
  .s0_rid     (lmem_axi_rid),
  .s0_rresp   (lmem_axi_rresp),
  .s0_rdata   (lmem_axi_rdata),
  .s0_rlast   (lmem_axi_rlast),
  .s0_rready  (lmem_axi_rready),

  .s0_awvalid (lmem_axi_awvalid),
  .s0_awready (lmem_axi_awready),

  .s0_wvalid  (lmem_axi_wvalid),
  .s0_wready  (lmem_axi_wready),

  .s0_bresp   (lmem_axi_bresp),
  .s0_bvalid  (lmem_axi_bvalid),
  .s0_bid     (lmem_axi_bid),
  .s0_bready  (lmem_axi_bready),


  .s1_arvalid (br_axi_arvalid),
  .s1_arready (br_axi_arready),

  .s1_rvalid  (br_axi_rvalid),
  .s1_rresp   (br_axi_rresp),
  .s1_rdata   (br_axi_rdata),
  .s1_rlast   (br_axi_rlast),
  .s1_rready  (br_axi_rready),

  .s1_awvalid (br_axi_awvalid),
  .s1_awready (br_axi_awready),

  .s1_wvalid  (br_axi_wvalid),
  .s1_wready  (br_axi_wready),

  .s1_bresp   (br_axi_bresp),
  .s1_bvalid  (br_axi_bvalid),
  .s1_bready  (br_axi_bready)
);

assign lmem_axi_awid     = mux_axi_awid;
assign lmem_axi_awaddr   = mux_axi_awaddr;
assign lmem_axi_awregion = mux_axi_awregion;
assign lmem_axi_awlen    = mux_axi_awlen;
assign lmem_axi_awsize   = mux_axi_awsize;
assign lmem_axi_awburst  = mux_axi_awburst;
assign lmem_axi_awlock   = mux_axi_awlock;
assign lmem_axi_awcache  = mux_axi_awcache;
assign lmem_axi_awprot   = mux_axi_awprot;
assign lmem_axi_awqos    = mux_axi_awqos;

assign lmem_axi_wdata    = mux_axi_wdata;
assign lmem_axi_wstrb    = mux_axi_wstrb;
assign lmem_axi_wlast    = mux_axi_wlast;

assign lmem_axi_arid     = mux_axi_arid;
assign lmem_axi_araddr   = mux_axi_araddr;
assign lmem_axi_arregion = mux_axi_arregion;
assign lmem_axi_arlen    = mux_axi_arlen;
assign lmem_axi_arsize   = mux_axi_arsize;
assign lmem_axi_arburst  = mux_axi_arburst;
assign lmem_axi_arlock   = mux_axi_arlock;
assign lmem_axi_arcache  = mux_axi_arcache;
assign lmem_axi_arprot   = mux_axi_arprot;
assign lmem_axi_arqos    = mux_axi_arqos;

assign lmem_axi_awuser   = mux_axi_awuser;
assign lmem_axi_wuser    = mux_axi_wuser;
assign lmem_axi_buser    = mux_axi_buser;
assign lmem_axi_aruser   = mux_axi_aruser;
assign lmem_axi_ruser    = mux_axi_ruser;


assign br_axi_awid       = mux_axi_awid;
assign br_axi_awaddr     = mux_axi_awaddr;
assign br_axi_awregion   = mux_axi_awregion;
assign br_axi_awlen      = mux_axi_awlen;
assign br_axi_awsize     = mux_axi_awsize;
assign br_axi_awburst    = mux_axi_awburst;
assign br_axi_awlock     = mux_axi_awlock;
assign br_axi_awcache    = mux_axi_awcache;
assign br_axi_awprot     = mux_axi_awprot;
assign br_axi_awqos      = mux_axi_awqos;

assign br_axi_wdata      = mux_axi_wdata;
assign br_axi_wstrb      = mux_axi_wstrb;
assign br_axi_wlast      = mux_axi_wlast;

assign br_axi_arid       = mux_axi_arid;
assign br_axi_araddr     = mux_axi_araddr;
assign br_axi_arregion   = mux_axi_arregion;
assign br_axi_arlen      = mux_axi_arlen;
assign br_axi_arsize     = mux_axi_arsize;
assign br_axi_arburst    = mux_axi_arburst;
assign br_axi_arlock     = mux_axi_arlock;
assign br_axi_arcache    = mux_axi_arcache;
assign br_axi_arprot     = mux_axi_arprot;
assign br_axi_arqos      = mux_axi_arqos;

assign br_axi_awuser     = mux_axi_awuser;
assign br_axi_wuser      = mux_axi_wuser;
assign br_axi_buser      = mux_axi_buser;
assign br_axi_aruser     = mux_axi_aruser;
assign br_axi_ruser      = mux_axi_ruser;


// Program memory
axi_slv # (
  .TAGW                (`RV_IFU_BUS_TAG),
  .AWREADY_DELAY_MIN   (0),
  .AWREADY_DELAY_MAX   (20),
  .WREADY_DELAY_MIN    (0),
  .WREADY_DELAY_MAX    (20),
  .ARREADY_DELAY_MIN   (0),
  .ARREADY_DELAY_MAX   (20),
  .WRITE_LATENCY_MIN   (0),
  .WRITE_LATENCY_MAX   (20),
  .READ_LATENCY_MIN    (0),
  .READ_LATENCY_MAX    (20)

) imem (

  .aclk    (core_clk),
  .rst_l   (rst_l_combined),

  .arvalid (ifu_axi_arvalid),
  .arready (ifu_axi_arready),
  .araddr  (ifu_axi_araddr),
  .arid    (ifu_axi_arid),
  .arlen   (ifu_axi_arlen),
  .arburst (ifu_axi_arburst),
  .arsize  (ifu_axi_arsize),

  .rvalid  (ifu_axi_rvalid),
  .rready  (ifu_axi_rready),
  .rdata   (ifu_axi_rdata),
  .rresp   (ifu_axi_rresp),
  .rid     (ifu_axi_rid),
  .rlast   (ifu_axi_rlast),

  .awvalid (1'b0),
  .awready (),
  .awaddr  ('0),
  .awid    ('0),
  .awlen   ('0),
  .awburst ('0),
  .awsize  ('0),

  .wdata   ('0),
  .wstrb   ('0),
  .wvalid  (1'b0),
  .wready  (),

  .bvalid  (),
  .bready  (1'b0),
  .bresp   (),
  .bid     ()
);

// Data memory
defparam lmem.TAGW = RV_MUX_BUS_TAG + 1;
//axi_slv #(.TAGW(`RV_LSU_BUS_TAG)) lmem(
axi_slv # (
  .AWREADY_DELAY_MIN   (0),
  .AWREADY_DELAY_MAX   (20),
  .WREADY_DELAY_MIN    (0),
  .WREADY_DELAY_MAX    (20),
  .ARREADY_DELAY_MIN   (0),
  .ARREADY_DELAY_MAX   (20),
  .WRITE_LATENCY_MIN   (0),
  .WRITE_LATENCY_MAX   (20),
  .READ_LATENCY_MIN    (0),
  .READ_LATENCY_MAX    (20)

) lmem (

  .aclk    (core_clk),
  .rst_l   (rst_l_combined),

  .arvalid (lmem_axi_arvalid),
  .arready (lmem_axi_arready),
  .araddr  (lmem_axi_araddr),
  .arid    (lmem_axi_arid),
  .arlen   (lmem_axi_arlen),
  .arburst (lmem_axi_arburst),
  .arsize  (lmem_axi_arsize),

  .rvalid  (lmem_axi_rvalid),
  .rready  (lmem_axi_rready),
  .rdata   (lmem_axi_rdata),
  .rresp   (lmem_axi_rresp),
  .rid     (lmem_axi_rid),
  .rlast   (lmem_axi_rlast),

  .awvalid (lmem_axi_awvalid),
  .awready (lmem_axi_awready),
  .awaddr  (lmem_axi_awaddr),
  .awid    (lmem_axi_awid),
  .awlen   (lmem_axi_awlen),
  .awburst (lmem_axi_awburst),
  .awsize  (lmem_axi_awsize),

  .wdata   (lmem_axi_wdata),
  .wstrb   (lmem_axi_wstrb),
  .wvalid  (lmem_axi_wvalid),
  .wready  (lmem_axi_wready),

  .bvalid  (lmem_axi_bvalid),
  .bready  (lmem_axi_bready),
  .bresp   (lmem_axi_bresp),
  .bid     (lmem_axi_bid)
);

`endif // RV_BUILD_AXI4

// ------------------------------------------------------------------
// ECC error injection (same mailbox commands as tb_top.sv: 0xe0-0xe4)
// ------------------------------------------------------------------
tb_top_pkg::veer_sram_error_injection_mode_t error_injection_mode = '0;

always @(negedge core_clk) begin
  if (mailbox_write && (mailbox_data[7:0] == 8'he0)) begin
    $display("[%0t] Injecting single bit ICCM error", $time);
    error_injection_mode.iccm_single_bit_error <= 1'b1;
  end
  else if (mailbox_write && (mailbox_data[7:0] == 8'he1)) begin
    $display("[%0t] Injecting double bit ICCM error", $time);
    error_injection_mode.iccm_double_bit_error <= 1'b1;
  end
  else if (mailbox_write && (mailbox_data[7:0] == 8'he2)) begin
    $display("[%0t] Injecting single bit DCCM error", $time);
    error_injection_mode.dccm_single_bit_error <= 1'b1;
  end
  else if (mailbox_write && (mailbox_data[7:0] == 8'he3)) begin
    $display("[%0t] Injecting double bit DCCM error", $time);
    error_injection_mode.dccm_double_bit_error <= 1'b1;
  end
  else if (mailbox_write && (mailbox_data[7:0] == 8'he4)) begin
    $display("[%0t] Disable ECC error injection", $time);
    error_injection_mode <= '0;
  end
end

// ------------------------------------------------------------------
// DCCM
// ------------------------------------------------------------------
if (pt.DCCM_ENABLE == 1) begin: Gen_dccm_enable
    `define EL2_LOCAL_DCCM_RAM_TEST_PORTS   .TEST1   (1'b0   ), \
                                            .RME     (1'b0   ), \
                                            .RM      (4'b0000), \
                                            .LS      (1'b0   ), \
                                            .DS      (1'b0   ), \
                                            .SD      (1'b0   ), \
                                            .TEST_RNM(1'b0   ), \
                                            .BC1     (1'b0   ), \
                                            .BC2     (1'b0   ), \

    localparam DCCM_INDEX_DEPTH = ((pt.DCCM_SIZE)*1024)/((pt.DCCM_BYTE_WIDTH)*(pt.DCCM_NUM_BANKS));  // Depth of memory bank

    // 8 Banks, 16KB each (2048 x 72)
    logic [pt.DCCM_NUM_BANKS-1:0][pt.DCCM_FDATA_WIDTH-1:0] dccm_wr_fdata_bank;
    logic [pt.DCCM_NUM_BANKS-1:0][pt.DCCM_FDATA_WIDTH-1:0] dccm_bank_fdout;
    logic [pt.DCCM_NUM_BANKS-1:0][pt.DCCM_FDATA_WIDTH-1:0] dccm_wdata_bitflip;
    int ii;

    always_ff @(el2_mem_export.clk) begin : inject_dccm_ecc_error
        if (~error_injection_mode.dccm_single_bit_error && ~error_injection_mode.dccm_double_bit_error) begin
            dccm_wdata_bitflip <= '{default:0};
        end else if (el2_mem_export.dccm_clken & el2_mem_export.dccm_wren_bank) begin
            for (ii=0; ii<pt.DCCM_NUM_BANKS; ii++) begin: dccm_bitflip_injection_loop
                dccm_wdata_bitflip[ii] <= get_bitflip_mask(error_injection_mode.dccm_double_bit_error);
            end
        end
    end

    for (genvar i=0; i<pt.DCCM_NUM_BANKS; i++) begin: dccm_loop
        assign dccm_wr_fdata_bank[i][pt.DCCM_FDATA_WIDTH-1:0] = {el2_mem_export.dccm_wr_ecc_bank[i], el2_mem_export.dccm_wr_data_bank[i]} ^ dccm_wdata_bitflip[i];
        assign el2_mem_export.dccm_bank_dout[i] = dccm_bank_fdout[i][31:0];
        assign el2_mem_export.dccm_bank_ecc[i]  = dccm_bank_fdout[i][38:32];

        if (DCCM_INDEX_DEPTH == 32768) begin : dccm
            ram_32768x39  dccm_bank (
                                    // Primary ports
                                    .ME(el2_mem_export.dccm_clken[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(el2_mem_export.dccm_wren_bank[i]),
                                    .ADR(el2_mem_export.dccm_addr_bank[i]),
                                    .D(dccm_wr_fdata_bank[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .Q(dccm_bank_fdout[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .ROP ( ),
                                    // These are used by SoC
                                    `EL2_LOCAL_DCCM_RAM_TEST_PORTS
                                    .*
                                    );
        end
        else if (DCCM_INDEX_DEPTH == 16384) begin : dccm
            ram_16384x39  dccm_bank (
                                    // Primary ports
                                    .ME(el2_mem_export.dccm_clken[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(el2_mem_export.dccm_wren_bank[i]),
                                    .ADR(el2_mem_export.dccm_addr_bank[i]),
                                    .D(dccm_wr_fdata_bank[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .Q(dccm_bank_fdout[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .ROP ( ),
                                    // These are used by SoC
                                    `EL2_LOCAL_DCCM_RAM_TEST_PORTS
                                    .*
                                    );
        end
        else if (DCCM_INDEX_DEPTH == 8192) begin : dccm
            ram_8192x39  dccm_bank (
                                    // Primary ports
                                    .ME(el2_mem_export.dccm_clken[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(el2_mem_export.dccm_wren_bank[i]),
                                    .ADR(el2_mem_export.dccm_addr_bank[i]),
                                    .D(dccm_wr_fdata_bank[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .Q(dccm_bank_fdout[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .ROP ( ),
                                    // These are used by SoC
                                    `EL2_LOCAL_DCCM_RAM_TEST_PORTS
                                    .*
                                    );
        end
        else if (DCCM_INDEX_DEPTH == 4096) begin : dccm
            ram_4096x39  dccm_bank (
                                    // Primary ports
                                    .ME(el2_mem_export.dccm_clken[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(el2_mem_export.dccm_wren_bank[i]),
                                    .ADR(el2_mem_export.dccm_addr_bank[i]),
                                    .D(dccm_wr_fdata_bank[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .Q(dccm_bank_fdout[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .ROP ( ),
                                    // These are used by SoC
                                    `EL2_LOCAL_DCCM_RAM_TEST_PORTS
                                    .*
                                    );
        end
        else if (DCCM_INDEX_DEPTH == 3072) begin : dccm
            ram_3072x39  dccm_bank (
                                    // Primary ports
                                    .ME(el2_mem_export.dccm_clken[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(el2_mem_export.dccm_wren_bank[i]),
                                    .ADR(el2_mem_export.dccm_addr_bank[i]),
                                    .D(dccm_wr_fdata_bank[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .Q(dccm_bank_fdout[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .ROP ( ),
                                    // These are used by SoC
                                    `EL2_LOCAL_DCCM_RAM_TEST_PORTS
                                    .*
                                    );
        end
        else if (DCCM_INDEX_DEPTH == 2048) begin : dccm
            ram_2048x39  dccm_bank (
                                    // Primary ports
                                    .ME(el2_mem_export.dccm_clken[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(el2_mem_export.dccm_wren_bank[i]),
                                    .ADR(el2_mem_export.dccm_addr_bank[i]),
                                    .D(dccm_wr_fdata_bank[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .Q(dccm_bank_fdout[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .ROP ( ),
                                    // These are used by SoC
                                    `EL2_LOCAL_DCCM_RAM_TEST_PORTS
                                    .*
                                    );
        end
        else if (DCCM_INDEX_DEPTH == 1024) begin : dccm
            ram_1024x39  dccm_bank (
                                    // Primary ports
                                    .ME(el2_mem_export.dccm_clken[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(el2_mem_export.dccm_wren_bank[i]),
                                    .ADR(el2_mem_export.dccm_addr_bank[i]),
                                    .D(dccm_wr_fdata_bank[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .Q(dccm_bank_fdout[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .ROP ( ),
                                    // These are used by SoC
                                    `EL2_LOCAL_DCCM_RAM_TEST_PORTS
                                    .*
                                    );
        end
        else if (DCCM_INDEX_DEPTH == 512) begin : dccm
            ram_512x39  dccm_bank (
                                    // Primary ports
                                    .ME(el2_mem_export.dccm_clken[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(el2_mem_export.dccm_wren_bank[i]),
                                    .ADR(el2_mem_export.dccm_addr_bank[i]),
                                    .D(dccm_wr_fdata_bank[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .Q(dccm_bank_fdout[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .ROP ( ),
                                    // These are used by SoC
                                    `EL2_LOCAL_DCCM_RAM_TEST_PORTS
                                    .*
                                    );
        end
        else if (DCCM_INDEX_DEPTH == 256) begin : dccm
            ram_256x39  dccm_bank (
                                    // Primary ports
                                    .ME(el2_mem_export.dccm_clken[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(el2_mem_export.dccm_wren_bank[i]),
                                    .ADR(el2_mem_export.dccm_addr_bank[i]),
                                    .D(dccm_wr_fdata_bank[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .Q(dccm_bank_fdout[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .ROP ( ),
                                    // These are used by SoC
                                    `EL2_LOCAL_DCCM_RAM_TEST_PORTS
                                    .*
                                    );
        end
        else if (DCCM_INDEX_DEPTH == 128) begin : dccm
            ram_128x39  dccm_bank (
                                    // Primary ports
                                    .ME(el2_mem_export.dccm_clken[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(el2_mem_export.dccm_wren_bank[i]),
                                    .ADR(el2_mem_export.dccm_addr_bank[i]),
                                    .D(dccm_wr_fdata_bank[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .Q(dccm_bank_fdout[i][pt.DCCM_FDATA_WIDTH-1:0]),
                                    .ROP ( ),
                                    // These are used by SoC
                                    `EL2_LOCAL_DCCM_RAM_TEST_PORTS
                                    .*
                                    );
        end
    end : dccm_loop
end :Gen_dccm_enable

// ------------------------------------------------------------------
// ICCM
// ------------------------------------------------------------------
if (pt.ICCM_ENABLE) begin : Gen_iccm_enable
  logic [pt.ICCM_NUM_BANKS-1:0][38:0] iccm_bank_wr_fdata;
  logic [pt.ICCM_NUM_BANKS-1:0][38:0] iccm_bank_fdout;
  logic [pt.ICCM_NUM_BANKS-1:0][38:0] iccm_wdata_bitflip;
  int jj;

  always_ff @(el2_mem_export.clk) begin : inject_iccm_ecc_error
      if (~error_injection_mode.iccm_single_bit_error && ~error_injection_mode.iccm_double_bit_error) begin
          iccm_wdata_bitflip <= '{default:0};
      end else if (el2_mem_export.iccm_clken & el2_mem_export.iccm_wren_bank) begin
          for (jj=0; jj<pt.ICCM_NUM_BANKS; jj++) begin: iccm_bitflip_injection_loop
              iccm_wdata_bitflip[jj] <= get_bitflip_mask(error_injection_mode.iccm_double_bit_error);
          end
      end
  end

    for (genvar i=0; i<pt.ICCM_NUM_BANKS; i++) begin: iccm_loop
        assign iccm_bank_wr_fdata[i][32+pt.ICCM_ECC_WIDTH-1:0] = {el2_mem_export.iccm_bank_wr_ecc[i], el2_mem_export.iccm_bank_wr_data[i]} ^ iccm_wdata_bitflip[i];
        assign el2_mem_export.iccm_bank_dout[i] = iccm_bank_fdout[i][31:0];
        assign el2_mem_export.iccm_bank_ecc[i]  = iccm_bank_fdout[i][32+pt.ICCM_ECC_WIDTH-1:32];

         if (pt.ICCM_INDEX_BITS == 6 ) begin : iccm
                   ram_64x39 iccm_bank (
                                         // Primary ports
                                         .CLK(el2_mem_export.clk),
                                         .ME(el2_mem_export.iccm_clken[i]),
                                         .WE(el2_mem_export.iccm_wren_bank[i]),
                                         .ADR(el2_mem_export.iccm_addr_bank[i]),
                                         .D(iccm_bank_wr_fdata[i][38:0]),
                                         .Q(iccm_bank_fdout[i][38:0]),
                                         .ROP ( ),
                                         // These are used by SoC
                                         .TEST1    (1'b0   ),
                                         .RME      (1'b0   ),
                                         .RM       (4'b0000),
                                         .LS       (1'b0   ),
                                         .DS       (1'b0   ),
                                         .SD       (1'b0   ) ,
                                         .TEST_RNM (1'b0   ),
                                         .BC1      (1'b0   ),
                                         .BC2      (1'b0   )

                                          );
         end // block: iccm

       else if (pt.ICCM_INDEX_BITS == 7 ) begin : iccm
                   ram_128x39 iccm_bank (
                                         // Primary ports
                                         .CLK(el2_mem_export.clk),
                                         .ME(el2_mem_export.iccm_clken[i]),
                                         .WE(el2_mem_export.iccm_wren_bank[i]),
                                         .ADR(el2_mem_export.iccm_addr_bank[i]),
                                         .D(iccm_bank_wr_fdata[i][38:0]),
                                         .Q(iccm_bank_fdout[i][38:0]),
                                         .ROP ( ),
                                         // These are used by SoC
                                         .TEST1    (1'b0   ),
                                         .RME      (1'b0   ),
                                         .RM       (4'b0000),
                                         .LS       (1'b0   ),
                                         .DS       (1'b0   ),
                                         .SD       (1'b0   ) ,
                                         .TEST_RNM (1'b0   ),
                                         .BC1      (1'b0   ),
                                         .BC2      (1'b0   )

                                          );
         end // block: iccm

         else if (pt.ICCM_INDEX_BITS == 8 ) begin : iccm
                   ram_256x39 iccm_bank (
                                         // Primary ports
                                         .CLK(el2_mem_export.clk),
                                         .ME(el2_mem_export.iccm_clken[i]),
                                         .WE(el2_mem_export.iccm_wren_bank[i]),
                                         .ADR(el2_mem_export.iccm_addr_bank[i]),
                                         .D(iccm_bank_wr_fdata[i][38:0]),
                                         .Q(iccm_bank_fdout[i][38:0]),
                                         .ROP ( ),
                                         // These are used by SoC
                                         .TEST1    (1'b0   ),
                                         .RME      (1'b0   ),
                                         .RM       (4'b0000),
                                         .LS       (1'b0   ),
                                         .DS       (1'b0   ),
                                         .SD       (1'b0   ) ,
                                         .TEST_RNM (1'b0   ),
                                         .BC1      (1'b0   ),
                                         .BC2      (1'b0   )

                                          );
         end // block: iccm
         else if (pt.ICCM_INDEX_BITS == 9 ) begin : iccm
                   ram_512x39 iccm_bank (
                                         // Primary ports
                                         .CLK(el2_mem_export.clk),
                                         .ME(el2_mem_export.iccm_clken[i]),
                                         .WE(el2_mem_export.iccm_wren_bank[i]),
                                         .ADR(el2_mem_export.iccm_addr_bank[i]),
                                         .D(iccm_bank_wr_fdata[i][38:0]),
                                         .Q(iccm_bank_fdout[i][38:0]),
                                         .ROP ( ),
                                         // These are used by SoC
                                         .TEST1    (1'b0   ),
                                         .RME      (1'b0   ),
                                         .RM       (4'b0000),
                                         .LS       (1'b0   ),
                                         .DS       (1'b0   ),
                                         .SD       (1'b0   ) ,
                                         .TEST_RNM (1'b0   ),
                                         .BC1      (1'b0   ),
                                         .BC2      (1'b0   )

                                          );
         end // block: iccm
         else if (pt.ICCM_INDEX_BITS == 10 ) begin : iccm
                   ram_1024x39 iccm_bank (
                                         // Primary ports
                                         .CLK(el2_mem_export.clk),
                                         .ME(el2_mem_export.iccm_clken[i]),
                                         .WE(el2_mem_export.iccm_wren_bank[i]),
                                         .ADR(el2_mem_export.iccm_addr_bank[i]),
                                         .D(iccm_bank_wr_fdata[i][38:0]),
                                         .Q(iccm_bank_fdout[i][38:0]),
                                         .ROP ( ),
                                         // These are used by SoC
                                         .TEST1    (1'b0   ),
                                         .RME      (1'b0   ),
                                         .RM       (4'b0000),
                                         .LS       (1'b0   ),
                                         .DS       (1'b0   ),
                                         .SD       (1'b0   ) ,
                                         .TEST_RNM (1'b0   ),
                                         .BC1      (1'b0   ),
                                         .BC2      (1'b0   )

                                          );
         end // block: iccm
         else if (pt.ICCM_INDEX_BITS == 11 ) begin : iccm
                   ram_2048x39 iccm_bank (
                                         // Primary ports
                                         .CLK(el2_mem_export.clk),
                                         .ME(el2_mem_export.iccm_clken[i]),
                                         .WE(el2_mem_export.iccm_wren_bank[i]),
                                         .ADR(el2_mem_export.iccm_addr_bank[i]),
                                         .D(iccm_bank_wr_fdata[i][38:0]),
                                         .Q(iccm_bank_fdout[i][38:0]),
                                         .ROP ( ),
                                         // These are used by SoC
                                         .TEST1    (1'b0   ),
                                         .RME      (1'b0   ),
                                         .RM       (4'b0000),
                                         .LS       (1'b0   ),
                                         .DS       (1'b0   ),
                                         .SD       (1'b0   ) ,
                                         .TEST_RNM (1'b0   ),
                                         .BC1      (1'b0   ),
                                         .BC2      (1'b0   )

                                          );
         end // block: iccm
         else if (pt.ICCM_INDEX_BITS == 12 ) begin : iccm
                   ram_4096x39 iccm_bank (
                                         // Primary ports
                                         .CLK(el2_mem_export.clk),
                                         .ME(el2_mem_export.iccm_clken[i]),
                                         .WE(el2_mem_export.iccm_wren_bank[i]),
                                         .ADR(el2_mem_export.iccm_addr_bank[i]),
                                         .D(iccm_bank_wr_fdata[i][38:0]),
                                         .Q(iccm_bank_fdout[i][38:0]),
                                         .ROP ( ),
                                         // These are used by SoC
                                         .TEST1    (1'b0   ),
                                         .RME      (1'b0   ),
                                         .RM       (4'b0000),
                                         .LS       (1'b0   ),
                                         .DS       (1'b0   ),
                                         .SD       (1'b0   ) ,
                                         .TEST_RNM (1'b0   ),
                                         .BC1      (1'b0   ),
                                         .BC2      (1'b0   )

                                          );
         end // block: iccm
         else if (pt.ICCM_INDEX_BITS == 13 ) begin : iccm
                   ram_8192x39 iccm_bank (
                                         // Primary ports
                                         .CLK(el2_mem_export.clk),
                                         .ME(el2_mem_export.iccm_clken[i]),
                                         .WE(el2_mem_export.iccm_wren_bank[i]),
                                         .ADR(el2_mem_export.iccm_addr_bank[i]),
                                         .D(iccm_bank_wr_fdata[i][38:0]),
                                         .Q(iccm_bank_fdout[i][38:0]),
                                         .ROP ( ),
                                         // These are used by SoC
                                         .TEST1    (1'b0   ),
                                         .RME      (1'b0   ),
                                         .RM       (4'b0000),
                                         .LS       (1'b0   ),
                                         .DS       (1'b0   ),
                                         .SD       (1'b0   ) ,
                                         .TEST_RNM (1'b0   ),
                                         .BC1      (1'b0   ),
                                         .BC2      (1'b0   )

                                          );
         end // block: iccm
         else if (pt.ICCM_INDEX_BITS == 14 ) begin : iccm
                   ram_16384x39 iccm_bank (
                                         // Primary ports
                                         .CLK(el2_mem_export.clk),
                                         .ME(el2_mem_export.iccm_clken[i]),
                                         .WE(el2_mem_export.iccm_wren_bank[i]),
                                         .ADR(el2_mem_export.iccm_addr_bank[i]),
                                         .D(iccm_bank_wr_fdata[i][38:0]),
                                         .Q(iccm_bank_fdout[i][38:0]),
                                         .ROP ( ),
                                         // These are used by SoC
                                         .TEST1    (1'b0   ),
                                         .RME      (1'b0   ),
                                         .RM       (4'b0000),
                                         .LS       (1'b0   ),
                                         .DS       (1'b0   ),
                                         .SD       (1'b0   ) ,
                                         .TEST_RNM (1'b0   ),
                                         .BC1      (1'b0   ),
                                         .BC2      (1'b0   )

                                          );
         end // block: iccm
         else begin : iccm
                   ram_32768x39 iccm_bank (
                                         // Primary ports
                                         .CLK(el2_mem_export.clk),
                                         .ME(el2_mem_export.iccm_clken[i]),
                                         .WE(el2_mem_export.iccm_wren_bank[i]),
                                         .ADR(el2_mem_export.iccm_addr_bank[i]),
                                         .D(iccm_bank_wr_fdata[i][38:0]),
                                         .Q(iccm_bank_fdout[i][38:0]),
                                         .ROP ( ),
                                         // These are used by SoC
                                         .TEST1    (1'b0   ),
                                         .RME      (1'b0   ),
                                         .RM       (4'b0000),
                                         .LS       (1'b0   ),
                                         .DS       (1'b0   ),
                                         .SD       (1'b0   ) ,
                                         .TEST_RNM (1'b0   ),
                                         .BC1      (1'b0   ),
                                         .BC2      (1'b0   )

                                          );
         end // block: iccm
    end : iccm_loop
end : Gen_iccm_enable

`include "icache_macros.svh"

// ICACHE DATA
 if (pt.ICACHE_WAYPACK == 0 ) begin : PACKED_0
    `EL2_TIE_OFF_PACKED
    for (genvar i=0; i<pt.ICACHE_NUM_WAYS; i++) begin: WAYS
      for (genvar k=0; k<pt.ICACHE_BANKS_WAY; k++) begin: BANKS_WAY   // 16B subbank
      if (pt.ICACHE_ECC) begin : ECC1
        if ($clog2(pt.ICACHE_DATA_DEPTH) == 13 )   begin : size_8192
           `EL2_IC_DATA_SRAM(8192,71,i,k)
        end
        else if ($clog2(pt.ICACHE_DATA_DEPTH) == 12 )   begin : size_4096
           `EL2_IC_DATA_SRAM(4096,71,i,k)
        end
        else if ($clog2(pt.ICACHE_DATA_DEPTH) == 11 ) begin : size_2048
           `EL2_IC_DATA_SRAM(2048,71,i,k)
        end
        else if ( $clog2(pt.ICACHE_DATA_DEPTH) == 10 ) begin : size_1024
           `EL2_IC_DATA_SRAM(1024,71,i,k)
        end
        else if ( $clog2(pt.ICACHE_DATA_DEPTH) == 9 ) begin : size_512
           `EL2_IC_DATA_SRAM(512,71,i,k)
        end
         else if ( $clog2(pt.ICACHE_DATA_DEPTH) == 8 ) begin : size_256
           `EL2_IC_DATA_SRAM(256,71,i,k)
         end
         else if ( $clog2(pt.ICACHE_DATA_DEPTH) == 7 ) begin : size_128
           `EL2_IC_DATA_SRAM(128,71,i,k)
         end
         else  begin : size_64
           `EL2_IC_DATA_SRAM(64,71,i,k)
         end
      end // if (pt.ICACHE_ECC)

     else  begin  : ECC0
        if ($clog2(pt.ICACHE_DATA_DEPTH) == 13 )   begin : size_8192
           `EL2_IC_DATA_SRAM(8192,68,i,k)
        end
        else if ($clog2(pt.ICACHE_DATA_DEPTH) == 12 )   begin : size_4096
           `EL2_IC_DATA_SRAM(4096,68,i,k)
        end
        else if ($clog2(pt.ICACHE_DATA_DEPTH) == 11 ) begin : size_2048
           `EL2_IC_DATA_SRAM(2048,68,i,k)
        end
        else if ( $clog2(pt.ICACHE_DATA_DEPTH) == 10 ) begin : size_1024
           `EL2_IC_DATA_SRAM(1024,68,i,k)
        end
        else if ( $clog2(pt.ICACHE_DATA_DEPTH) == 9 ) begin : size_512
           `EL2_IC_DATA_SRAM(512,68,i,k)
        end
         else if ( $clog2(pt.ICACHE_DATA_DEPTH) == 8 ) begin : size_256
           `EL2_IC_DATA_SRAM(256,68,i,k)
         end
         else if ( $clog2(pt.ICACHE_DATA_DEPTH) == 7 ) begin : size_128
           `EL2_IC_DATA_SRAM(128,68,i,k)
         end
         else  begin : size_64
           `EL2_IC_DATA_SRAM(64,68,i,k)
         end
      end // else: !if(pt.ICACHE_ECC)
      end // block: BANKS_WAY
   end // block: WAYS

 end // block: PACKED_0

 // WAY PACKED
 else begin : PACKED_10

 `EL2_TIE_OFF_NON_PACKED
 // generate IC DATA PACKED SRAMS for 2/4 ways
  for (genvar k=0; k<pt.ICACHE_BANKS_WAY; k++) begin: BANKS_WAY   // 16B subbank
     if (pt.ICACHE_ECC) begin : ECC1
        // SRAMS with ECC (single/double detect; no correct)
        if ($clog2(pt.ICACHE_DATA_DEPTH) == 13 )   begin : size_8192
           if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(8192,284,71,k)    // 64b data + 7b ecc
           end // block: WAYS
           else   begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(8192,142,71,k)
           end // block: WAYS
        end // block: size_8192

        else if ($clog2(pt.ICACHE_DATA_DEPTH) == 12 )   begin : size_4096
           if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(4096,284,71,k)
           end // block: WAYS
           else   begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(4096,142,71,k)
           end // block: WAYS
        end // block: size_4096

        else if ($clog2(pt.ICACHE_DATA_DEPTH) == 11 ) begin : size_2048
           if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(2048,284,71,k)
           end // block: WAYS
           else   begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(2048,142,71,k)
           end // block: WAYS
        end // block: size_2048

        else if ( $clog2(pt.ICACHE_DATA_DEPTH) == 10 ) begin : size_1024
           if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(1024,284,71,k)
           end // block: WAYS
           else   begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(1024,142,71,k)
           end // block: WAYS
        end // block: size_1024

        else if ( $clog2(pt.ICACHE_DATA_DEPTH) == 9 ) begin : size_512
           if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(512,284,71,k)
           end // block: WAYS
           else   begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(512,142,71,k)
           end // block: WAYS
        end // block: size_512

        else if ( $clog2(pt.ICACHE_DATA_DEPTH) == 8 ) begin : size_256
           if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(256,284,71,k)
           end // block: WAYS
           else   begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(256,142,71,k)
           end // block: WAYS
        end // block: size_256

        else if ( $clog2(pt.ICACHE_DATA_DEPTH) == 7 ) begin : size_128
           if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(128,284,71,k)
           end // block: WAYS
           else   begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(128,142,71,k)
           end // block: WAYS
        end // block: size_128

        else  begin : size_64
           if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(64,284,71,k)
           end // block: WAYS
           else   begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(64,142,71,k)
           end // block: WAYS
        end // block: size_64
       end // if (pt.ICACHE_ECC)

     else  begin  : ECC0
        // SRAMs with parity
        if ($clog2(pt.ICACHE_DATA_DEPTH) == 13 )   begin : size_8192
           if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(8192,272,68,k)    // 64b data + 4b parity
           end // block: WAYS
           else   begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(8192,136,68,k)
           end // block: WAYS
        end // block: size_8192

        else if ($clog2(pt.ICACHE_DATA_DEPTH) == 12 )   begin : size_4096
           if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(4096,272,68,k)
           end // block: WAYS
           else   begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(4096,136,68,k)
           end // block: WAYS
        end // block: size_4096

        else if ($clog2(pt.ICACHE_DATA_DEPTH) == 11 ) begin : size_2048
           if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(2048,272,68,k)
           end // block: WAYS
           else   begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(2048,136,68,k)
           end // block: WAYS
        end // block: size_2048

        else if ( $clog2(pt.ICACHE_DATA_DEPTH) == 10 ) begin : size_1024
           if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(1024,272,68,k)
           end // block: WAYS
           else   begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(1024,136,68,k)
           end // block: WAYS
        end // block: size_1024

        else if ( $clog2(pt.ICACHE_DATA_DEPTH) == 9 ) begin : size_512
           if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(512,272,68,k)
           end // block: WAYS
           else   begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(512,136,68,k)
           end // block: WAYS
        end // block: size_512

        else if ( $clog2(pt.ICACHE_DATA_DEPTH) == 8 ) begin : size_256
           if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(256,272,68,k)
           end // block: WAYS
           else   begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(256,136,68,k)
           end // block: WAYS
        end // block: size_256

        else if ( $clog2(pt.ICACHE_DATA_DEPTH) == 7 ) begin : size_128
           if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(128,272,68,k)
           end // block: WAYS
           else   begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(128,136,68,k)
           end // block: WAYS
        end // block: size_128

        else  begin : size_64
           if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(64,272,68,k)
           end // block: WAYS
           else   begin : WAYS
              `EL2_PACKED_IC_DATA_SRAM(64,136,68,k)
           end // block: WAYS
        end // block: size_64
     end // block: ECC0
     end // block: BANKS_WAY
 end // block: PACKED_10


// ICACHE TAG
if (pt.ICACHE_WAYPACK == 0 ) begin : PACKED_11
    for (genvar i=0; i<pt.ICACHE_NUM_WAYS; i++) begin: WAYS
        if (pt.ICACHE_TAG_DEPTH == 32)   begin : size_32
                 `EL2_IC_TAG_SRAM(32,26,i)
        end // if (pt.ICACHE_TAG_DEPTH == 32)
        if (pt.ICACHE_TAG_DEPTH == 64)   begin : size_64
                 `EL2_IC_TAG_SRAM(64,26,i)
        end // if (pt.ICACHE_TAG_DEPTH == 64)
        if (pt.ICACHE_TAG_DEPTH == 128)   begin : size_128
                 `EL2_IC_TAG_SRAM(128,26,i)
        end // if (pt.ICACHE_TAG_DEPTH == 128)
        if (pt.ICACHE_TAG_DEPTH == 256)   begin : size_256
                 `EL2_IC_TAG_SRAM(256,26,i)
        end // if (pt.ICACHE_TAG_DEPTH == 256)
        if (pt.ICACHE_TAG_DEPTH == 512)   begin : size_512
                 `EL2_IC_TAG_SRAM(512,26,i)
        end // if (pt.ICACHE_TAG_DEPTH == 512)
        if (pt.ICACHE_TAG_DEPTH == 1024)   begin : size_1024
                 `EL2_IC_TAG_SRAM(1024,26,i)
        end // if (pt.ICACHE_TAG_DEPTH == 1024)
        if (pt.ICACHE_TAG_DEPTH == 2048)   begin : size_2048
                 `EL2_IC_TAG_SRAM(2048,26,i)
        end // if (pt.ICACHE_TAG_DEPTH == 2048)
        if (pt.ICACHE_TAG_DEPTH == 4096)   begin  : size_4096
                 `EL2_IC_TAG_SRAM(4096,26,i)
        end // if (pt.ICACHE_TAG_DEPTH == 4096)
   end // block: WAYS
 end // block: PACKED_11

 else begin : PACKED_1
    if (pt.ICACHE_ECC) begin  : ECC1
      if (pt.ICACHE_TAG_DEPTH == 32)   begin : size_32
        if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(32,104)
        end // block: WAYS
      else begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(32,52)
        end // block: WAYS
      end // if (pt.ICACHE_TAG_DEPTH == 32

      if (pt.ICACHE_TAG_DEPTH == 64)   begin : size_64
        if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(64,104)
        end // block: WAYS
      else begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(64,52)
        end // block: WAYS
      end // block: size_64

      if (pt.ICACHE_TAG_DEPTH == 128)   begin : size_128
       if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(128,104)
      end // block: WAYS
      else begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(128,52)
      end // block: WAYS

      end // block: size_128

      if (pt.ICACHE_TAG_DEPTH == 256)   begin : size_256
       if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(256,104)
        end // block: WAYS
       else begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(256,52)
        end // block: WAYS
      end // block: size_256

      if (pt.ICACHE_TAG_DEPTH == 512)   begin : size_512
       if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(512,104)
        end // block: WAYS
       else begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(512,52)
        end // block: WAYS
      end // block: size_512

      if (pt.ICACHE_TAG_DEPTH == 1024)   begin : size_1024
         if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(1024,104)
        end // block: WAYS
       else begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(1024,52)
        end // block: WAYS
      end // block: size_1024

      if (pt.ICACHE_TAG_DEPTH == 2048)   begin : size_2048
       if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(2048,104)
        end // block: WAYS
       else begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(2048,52)
        end // block: WAYS
      end // block: size_2048

      if (pt.ICACHE_TAG_DEPTH == 4096)   begin  : size_4096
       if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(4096,104)
        end // block: WAYS
       else begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(4096,52)
        end // block: WAYS
      end // block: size_4096
   end // block: ECC1

   else  begin : ECC0
      if (pt.ICACHE_TAG_DEPTH == 32)   begin : size_32
        if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(32,88)
        end // block: WAYS
      else begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(32,44)
        end // block: WAYS
      end // if (pt.ICACHE_TAG_DEPTH == 32

      if (pt.ICACHE_TAG_DEPTH == 64)   begin : size_64
        if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(64,88)
        end // block: WAYS
      else begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(64,44)
        end // block: WAYS
      end // block: size_64

      if (pt.ICACHE_TAG_DEPTH == 128)   begin : size_128
       if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(128,88)
      end // block: WAYS
      else begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(128,44)
      end // block: WAYS

      end // block: size_128

      if (pt.ICACHE_TAG_DEPTH == 256)   begin : size_256
       if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(256,88)
        end // block: WAYS
       else begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(256,44)
        end // block: WAYS
      end // block: size_256

      if (pt.ICACHE_TAG_DEPTH == 512)   begin : size_512
       if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(512,88)
        end // block: WAYS
       else begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(512,44)
        end // block: WAYS
      end // block: size_512

      if (pt.ICACHE_TAG_DEPTH == 1024)   begin : size_1024
         if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(1024,88)
        end // block: WAYS
       else begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(1024,44)
        end // block: WAYS
      end // block: size_1024

      if (pt.ICACHE_TAG_DEPTH == 2048)   begin : size_2048
       if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(2048,88)
        end // block: WAYS
       else begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(2048,44)
        end // block: WAYS
      end // block: size_2048

      if (pt.ICACHE_TAG_DEPTH == 4096)   begin  : size_4096
       if (pt.ICACHE_NUM_WAYS == 4) begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(4096,88)
        end // block: WAYS
       else begin : WAYS
                 `EL2_IC_TAG_PACKED_SRAM(4096,44)
        end // block: WAYS
      end // block: size_4096
   end // block: ECC0
end // block: PACKED_1
// end ICACHE TAG


// ------------------------------------------------------------------
// VeeR core
// ------------------------------------------------------------------

veer_wrapper rvtop_wrapper (
    .rst_l                  (rst_l_combined ),
    .dbg_rst_l              (porst_l       ),
    .clk                    (core_clk      ),
    .rst_vec                (`RV_RESET_VEC >> 1), // rst_vec is [31:1]
    .nmi_int                (nmi_int       ),
    .nmi_vec                (32'hEE000000),
    .jtag_id                (jtag_id[31:1]),

`ifdef RV_BUILD_AHB_LITE
    .haddr                  (ic_haddr      ),
    .hburst                 (ic_hburst     ),
    .hmastlock              (ic_hmastlock  ),
    .hprot                  (ic_hprot      ),
    .hsize                  (ic_hsize      ),
    .htrans                 (ic_htrans     ),
    .hwrite                 (ic_hwrite     ),
    .hrdata                 (ic_hrdata[63:0]),
    .hready                 (ic_hready     ),
    .hresp                  (ic_hresp      ),

    //---------------------------------------------------------------
    // Debug AHB Master
    //---------------------------------------------------------------
    .sb_haddr               (sb_haddr      ),
    .sb_hburst              (sb_hburst     ),
    .sb_hmastlock           (sb_hmastlock  ),
    .sb_hprot               (sb_hprot      ),
    .sb_hsize               (sb_hsize      ),
    .sb_htrans              (sb_htrans     ),
    .sb_hwrite              (sb_hwrite     ),
    .sb_hwdata              (sb_hwdata     ),

    .sb_hrdata              (sb_hrdata     ),
    .sb_hready              (sb_hready     ),
    .sb_hresp               (sb_hresp      ),

    //---------------------------------------------------------------
    // LSU AHB Master
    //---------------------------------------------------------------
    .lsu_haddr              (lsu_haddr       ),
    .lsu_hburst             (lsu_hburst      ),
    .lsu_hmastlock          (lsu_hmastlock   ),
    .lsu_hprot              (lsu_hprot       ),
    .lsu_hsize              (lsu_hsize       ),
    .lsu_htrans             (lsu_htrans      ),
    .lsu_hwrite             (lsu_hwrite      ),
    .lsu_hwdata             (lsu_hwdata      ),

    .lsu_hrdata             (lsu_hrdata[63:0]),
    .lsu_hready             (lsu_hready      ),
    .lsu_hresp              (lsu_hresp       ),

    //---------------------------------------------------------------
    // DMA Slave
    //---------------------------------------------------------------
    .dma_haddr              (dma_haddr),
    .dma_hburst             (dma_hburst),
    .dma_hmastlock          (dma_hmastlock),
    .dma_hprot              (dma_hprot),
    .dma_hsize              (dma_hsize),
    .dma_htrans             (dma_htrans),
    .dma_hwrite             (dma_hwrite),
    .dma_hwdata             (dma_hwdata),

    .dma_hrdata             (dma_hrdata    ),
    .dma_hresp              (dma_hresp     ),
    .dma_hsel               (dma_hsel      ),
    .dma_hreadyin           (dma_hready_out  ),
    .dma_hreadyout          (dma_hready_out  ),

`endif // RV_BUILD_AHB_LITE
`ifdef RV_BUILD_AXI4

    //-------------------------- LSU AXI signals--------------------------
    // AXI Write Channels
    .lsu_axi_awvalid        (lsu_axi_awvalid),
    .lsu_axi_awready        (lsu_axi_awready),
    .lsu_axi_awid           (lsu_axi_awid),
    .lsu_axi_awaddr         (lsu_axi_awaddr),
    .lsu_axi_awregion       (lsu_axi_awregion),
    .lsu_axi_awlen          (lsu_axi_awlen),
    .lsu_axi_awsize         (lsu_axi_awsize),
    .lsu_axi_awburst        (lsu_axi_awburst),
    .lsu_axi_awlock         (lsu_axi_awlock),
    .lsu_axi_awcache        (lsu_axi_awcache),
    .lsu_axi_awprot         (lsu_axi_awprot),
    .lsu_axi_awqos          (lsu_axi_awqos),

    .lsu_axi_wvalid         (lsu_axi_wvalid),
    .lsu_axi_wready         (lsu_axi_wready),
    .lsu_axi_wdata          (lsu_axi_wdata),
    .lsu_axi_wstrb          (lsu_axi_wstrb),
    .lsu_axi_wlast          (lsu_axi_wlast),

    .lsu_axi_bvalid         (lsu_axi_bvalid),
    .lsu_axi_bready         (lsu_axi_bready),
    .lsu_axi_bresp          (lsu_axi_bresp),
    .lsu_axi_bid            (lsu_axi_bid),


    .lsu_axi_arvalid        (lsu_axi_arvalid),
    .lsu_axi_arready        (lsu_axi_arready),
    .lsu_axi_arid           (lsu_axi_arid),
    .lsu_axi_araddr         (lsu_axi_araddr),
    .lsu_axi_arregion       (lsu_axi_arregion),
    .lsu_axi_arlen          (lsu_axi_arlen),
    .lsu_axi_arsize         (lsu_axi_arsize),
    .lsu_axi_arburst        (lsu_axi_arburst),
    .lsu_axi_arlock         (lsu_axi_arlock),
    .lsu_axi_arcache        (lsu_axi_arcache),
    .lsu_axi_arprot         (lsu_axi_arprot),
    .lsu_axi_arqos          (lsu_axi_arqos),

    .lsu_axi_rvalid         (lsu_axi_rvalid),
    .lsu_axi_rready         (lsu_axi_rready),
    .lsu_axi_rid            (lsu_axi_rid),
    .lsu_axi_rdata          (lsu_axi_rdata),
    .lsu_axi_rresp          (lsu_axi_rresp),
    .lsu_axi_rlast          (lsu_axi_rlast),

    //-------------------------- IFU AXI signals--------------------------
    // AXI Write Channels
    .ifu_axi_awvalid        (ifu_axi_awvalid),
    .ifu_axi_awready        (ifu_axi_awready),
    .ifu_axi_awid           (ifu_axi_awid),
    .ifu_axi_awaddr         (ifu_axi_awaddr),
    .ifu_axi_awregion       (ifu_axi_awregion),
    .ifu_axi_awlen          (ifu_axi_awlen),
    .ifu_axi_awsize         (ifu_axi_awsize),
    .ifu_axi_awburst        (ifu_axi_awburst),
    .ifu_axi_awlock         (ifu_axi_awlock),
    .ifu_axi_awcache        (ifu_axi_awcache),
    .ifu_axi_awprot         (ifu_axi_awprot),
    .ifu_axi_awqos          (ifu_axi_awqos),

    .ifu_axi_wvalid         (ifu_axi_wvalid),
    .ifu_axi_wready         (ifu_axi_wready),
    .ifu_axi_wdata          (ifu_axi_wdata),
    .ifu_axi_wstrb          (ifu_axi_wstrb),
    .ifu_axi_wlast          (ifu_axi_wlast),

    .ifu_axi_bvalid         (ifu_axi_bvalid),
    .ifu_axi_bready         (ifu_axi_bready),
    .ifu_axi_bresp          (ifu_axi_bresp),
    .ifu_axi_bid            (ifu_axi_bid),

    .ifu_axi_arvalid        (ifu_axi_arvalid),
    .ifu_axi_arready        (ifu_axi_arready),
    .ifu_axi_arid           (ifu_axi_arid),
    .ifu_axi_araddr         (ifu_axi_araddr),
    .ifu_axi_arregion       (ifu_axi_arregion),
    .ifu_axi_arlen          (ifu_axi_arlen),
    .ifu_axi_arsize         (ifu_axi_arsize),
    .ifu_axi_arburst        (ifu_axi_arburst),
    .ifu_axi_arlock         (ifu_axi_arlock),
    .ifu_axi_arcache        (ifu_axi_arcache),
    .ifu_axi_arprot         (ifu_axi_arprot),
    .ifu_axi_arqos          (ifu_axi_arqos),

    .ifu_axi_rvalid         (ifu_axi_rvalid),
    .ifu_axi_rready         (ifu_axi_rready),
    .ifu_axi_rid            (ifu_axi_rid),
    .ifu_axi_rdata          (ifu_axi_rdata),
    .ifu_axi_rresp          (ifu_axi_rresp),
    .ifu_axi_rlast          (ifu_axi_rlast),

    //-------------------------- SB AXI signals--------------------------
    // AXI Write Channels
    .sb_axi_awvalid         (sb_axi_awvalid),
    .sb_axi_awready         (sb_axi_awready),
    .sb_axi_awid            (sb_axi_awid),
    .sb_axi_awaddr          (sb_axi_awaddr),
    .sb_axi_awregion        (sb_axi_awregion),
    .sb_axi_awlen           (sb_axi_awlen),
    .sb_axi_awsize          (sb_axi_awsize),
    .sb_axi_awburst         (sb_axi_awburst),
    .sb_axi_awlock          (sb_axi_awlock),
    .sb_axi_awcache         (sb_axi_awcache),
    .sb_axi_awprot          (sb_axi_awprot),
    .sb_axi_awqos           (sb_axi_awqos),

    .sb_axi_wvalid          (sb_axi_wvalid),
    .sb_axi_wready          (sb_axi_wready),
    .sb_axi_wdata           (sb_axi_wdata),
    .sb_axi_wstrb           (sb_axi_wstrb),
    .sb_axi_wlast           (sb_axi_wlast),

    .sb_axi_bvalid          (sb_axi_bvalid),
    .sb_axi_bready          (sb_axi_bready),
    .sb_axi_bresp           (sb_axi_bresp),
    .sb_axi_bid             (sb_axi_bid),


    .sb_axi_arvalid         (sb_axi_arvalid),
    .sb_axi_arready         (sb_axi_arready),
    .sb_axi_arid            (sb_axi_arid),
    .sb_axi_araddr          (sb_axi_araddr),
    .sb_axi_arregion        (sb_axi_arregion),
    .sb_axi_arlen           (sb_axi_arlen),
    .sb_axi_arsize          (sb_axi_arsize),
    .sb_axi_arburst         (sb_axi_arburst),
    .sb_axi_arlock          (sb_axi_arlock),
    .sb_axi_arcache         (sb_axi_arcache),
    .sb_axi_arprot          (sb_axi_arprot),
    .sb_axi_arqos           (sb_axi_arqos),

    .sb_axi_rvalid          (sb_axi_rvalid),
    .sb_axi_rready          (sb_axi_rready),
    .sb_axi_rid             (sb_axi_rid),
    .sb_axi_rdata           (sb_axi_rdata),
    .sb_axi_rresp           (sb_axi_rresp),
    .sb_axi_rlast           (sb_axi_rlast),

    //-------------------------- DMA AXI signals--------------------------
    // AXI Write Channels
    .dma_axi_awvalid        (dma_axi_awvalid),
    .dma_axi_awready        (dma_axi_awready),
    .dma_axi_awid           (dma_axi_awid),
    .dma_axi_awaddr         (dma_axi_awaddr),
    .dma_axi_awsize         (dma_axi_awsize),
    .dma_axi_awprot         (dma_axi_awprot),
    .dma_axi_awlen          (dma_axi_awlen),
    .dma_axi_awburst        (dma_axi_awburst),


    .dma_axi_wvalid         (dma_axi_wvalid),
    .dma_axi_wready         (dma_axi_wready),
    .dma_axi_wdata          (dma_axi_wdata),
    .dma_axi_wstrb          (dma_axi_wstrb),
    .dma_axi_wlast          (dma_axi_wlast),

    .dma_axi_bvalid         (dma_axi_bvalid),
    .dma_axi_bready         (dma_axi_bready),
    .dma_axi_bresp          (dma_axi_bresp),
    .dma_axi_bid            (dma_axi_bid),


    .dma_axi_arvalid        (dma_axi_arvalid),
    .dma_axi_arready        (dma_axi_arready),
    .dma_axi_arid           (dma_axi_arid),
    .dma_axi_araddr         (dma_axi_araddr),
    .dma_axi_arsize         (dma_axi_arsize),
    .dma_axi_arprot         (dma_axi_arprot),
    .dma_axi_arlen          (dma_axi_arlen),
    .dma_axi_arburst        (dma_axi_arburst),

    .dma_axi_rvalid         (dma_axi_rvalid),
    .dma_axi_rready         (dma_axi_rready),
    .dma_axi_rid            (dma_axi_rid),
    .dma_axi_rdata          (dma_axi_rdata),
    .dma_axi_rresp          (dma_axi_rresp),
    .dma_axi_rlast          (dma_axi_rlast),
`endif
    .timer_int              (timer_int ),
    .extintsrc_req          (extintsrc_req ),

    .lsu_bus_clk_en         (1'b1  ),// Clock ratio b/w cpu core clk & AHB master interface
    .ifu_bus_clk_en         (1'b1  ),// Clock ratio b/w cpu core clk & AHB master interface
    .dbg_bus_clk_en         (1'b1  ),// Clock ratio b/w cpu core clk & AHB Debug master interface
    .dma_bus_clk_en         (dma_bus_clk_en),// Clock ratio b/w cpu core clk & AHB slave interface

    .trace_rv_i_insn_ip     (trace_rv_i_insn_ip),
    .trace_rv_i_address_ip  (trace_rv_i_address_ip),
    .trace_rv_i_valid_ip    (trace_rv_i_valid_ip),
    .trace_rv_i_exception_ip(trace_rv_i_exception_ip),
    .trace_rv_i_ecause_ip   (trace_rv_i_ecause_ip),
    .trace_rv_i_interrupt_ip(trace_rv_i_interrupt_ip),
    .trace_rv_i_tval_ip     (trace_rv_i_tval_ip),

    .jtag_tck               (jtag_tck),
    .jtag_tms               (jtag_tms),
    .jtag_tdi               (jtag_tdi),
    .jtag_trst_n            (jtag_trst_n),
    .jtag_tdo               (jtag_tdo),
    .jtag_tdoEn             (),

    .mpc_debug_halt_ack     (mpc_debug_halt_ack),
    .mpc_debug_halt_req     (mpc_debug_halt_req),
    .mpc_debug_run_ack      (mpc_debug_run_ack),
    .mpc_debug_run_req      (mpc_debug_run_req),
    .mpc_reset_run_req      (1'b1),             // Start running after reset
    .debug_brkpt_status     (debug_brkpt_status),

    .i_cpu_halt_req         (i_cpu_halt_req ),    // Async halt req to CPU
    .o_cpu_halt_ack         (o_cpu_halt_ack ),    // core response to halt
    .o_cpu_halt_status      (o_cpu_halt_status ), // 1'b1 indicates core is halted
    .i_cpu_run_req          (i_cpu_run_req ),     // Async restart req to CPU
    .o_debug_mode_status    (o_debug_mode_status),
    .o_cpu_run_ack          (o_cpu_run_ack ),     // Core response to run req

    .dec_tlu_perfcnt0       (),
    .dec_tlu_perfcnt1       (),
    .dec_tlu_perfcnt2       (),
    .dec_tlu_perfcnt3       (),

    .mem_clk                (el2_mem_export.clk),

    .iccm_clken             (el2_mem_export.iccm_clken),
    .iccm_wren_bank         (el2_mem_export.iccm_wren_bank),
    .iccm_addr_bank         (el2_mem_export.iccm_addr_bank),
    .iccm_bank_wr_data      (el2_mem_export.iccm_bank_wr_data),
    .iccm_bank_wr_ecc       (el2_mem_export.iccm_bank_wr_ecc),
    .iccm_bank_dout         (el2_mem_export.iccm_bank_dout),
    .iccm_bank_ecc          (el2_mem_export.iccm_bank_ecc),

    .dccm_clken             (el2_mem_export.dccm_clken),
    .dccm_wren_bank         (el2_mem_export.dccm_wren_bank),
    .dccm_addr_bank         (el2_mem_export.dccm_addr_bank),
    .dccm_wr_data_bank      (el2_mem_export.dccm_wr_data_bank),
    .dccm_wr_ecc_bank       (el2_mem_export.dccm_wr_ecc_bank),
    .dccm_bank_dout         (el2_mem_export.dccm_bank_dout),
    .dccm_bank_ecc          (el2_mem_export.dccm_bank_ecc),

    .ic_tag_clken_final         (el2_mem_export.ic_tag_clken_final),
    .ic_tag_wren_q              (el2_mem_export.ic_tag_wren_q),
    .ic_tag_wren_biten_vec      (el2_mem_export.ic_tag_wren_biten_vec),
    .ic_tag_wr_data             (el2_mem_export.ic_tag_wr_data),
    .ic_rw_addr_q               (el2_mem_export.ic_rw_addr_q),
    .ic_tag_data_raw_packed_pre (el2_mem_export.ic_tag_data_raw_packed_pre),
    .ic_tag_data_raw_pre        (el2_mem_export.ic_tag_data_raw_pre),
    .ic_b_sb_wren               (el2_mem_export.ic_b_sb_wren),
    .ic_b_sb_bit_en_vec         (el2_mem_export.ic_b_sb_bit_en_vec),
    .ic_sb_wr_data              (el2_mem_export.ic_sb_wr_data),
    .ic_rw_addr_bank_q          (el2_mem_export.ic_rw_addr_bank_q),
    .wb_packeddout_pre          (el2_mem_export.wb_packeddout_pre),
    .ic_bank_way_clken_final    (el2_mem_export.ic_bank_way_clken_final),
    .ic_bank_way_clken_final_up (el2_mem_export.ic_bank_way_clken_final_up),
    .wb_dout_pre_up             (el2_mem_export.wb_dout_pre_up),

    .iccm_ecc_single_error      (),
    .iccm_ecc_double_error      (),
    .dccm_ecc_single_error      (),
    .dccm_ecc_double_error      (),
    .dccm_write_readback_error  (),

    .core_active_0          (core_active_0),
    .core_active_1          (core_active_1),
    .core_active_2          (core_active_2),

    .soft_int               (soft_int),
    .core_id                ('0),
    .scan_mode              (1'b0),        // To enable scan mode
    .mbist_mode             (1'b0),        // to enable mbist

    .dmi_core_enable        (dmi_core_enable),
    .dmi_uncore_enable      (),
    .dmi_uncore_en          (),
    .dmi_uncore_wr_en       (),
    .dmi_uncore_addr        (),
    .dmi_uncore_wdata       (),
    .dmi_uncore_rdata       (),
    .dmi_active             (),

    .tmr_fatal              (tmr_fatal),
    .tmr_recovery_init      (tmr_recovery_init),
    .tmr_recovery_pending   (tmr_recovery_pending),
    .tmr_recovery_fault     (tmr_recovery_fault),
    .tmr_core_fault_0       (tmr_core_fault[0]),
    .tmr_core_fault_1       (tmr_core_fault[1]),
    .tmr_core_fault_2       (tmr_core_fault[2])
);

// ------------------------------------------------------------------
// JTAG
// ------------------------------------------------------------------
`ifdef RV_OPENOCD_TEST
jtagdpi #(
    .Name           ("jtag0"),
    .ListenPort     (5000)
) jtagdpi (
    .clk_i          (core_clk),
    .rst_ni         (rst_l),
    .jtag_tck       (jtag_tck),
    .jtag_tms       (jtag_tms),
    .jtag_tdi       (jtag_tdi),
    .jtag_tdo       (jtag_tdo),
    .jtag_trst_n    (jtag_trst_n),
    .jtag_srst_n    ()
);
`else
  assign jtag_tck    = 1'b0;
  assign jtag_tms    = 1'b0;
  assign jtag_tdi    = 1'b0;
  assign jtag_trst_n = 1'b1;
`endif

// ------------------------------------------------------------------
// AXI DMA transaction injector
// ------------------------------------------------------------------
localparam bit [31:0] ICCM_RANGE_END = pt.ICCM_SADR[31:0] | (32'hFFFF_FFFF >> (32 - pt.ICCM_BITS));
localparam bit [31:0] ICCM_RANGE_BEG = ICCM_RANGE_END - 1024; // Access the last 1024B only

localparam bit [31:0] DCCM_RANGE_END = pt.DCCM_SADR[31:0] | (32'hFFFF_FFFF >> (32 - pt.DCCM_BITS));
localparam bit [31:0] DCCM_RANGE_BEG = DCCM_RANGE_END - 1024; // Access the last 1024B only

logic dma_axi_inj_enable;

initial begin
  dma_axi_inj_enable = 0;
  if ($test$plusargs("enable_dma_inj")) begin
    dma_axi_inj_enable = 1;
  end
end

axi_mst # (
  .TAGW        (RV_MUX_BUS_TAG),
  .TAGC        (1 << RV_MUX_BUS_TAG),
  .ADDR_N      (2),
  .ADDR_LO     ({ICCM_RANGE_BEG, DCCM_RANGE_BEG}),
  .ADDR_HI     ({ICCM_RANGE_END, DCCM_RANGE_END})

) dma_axi_inj (

  .aclk        (dma_bus_clk),
  .aresetn     (rst_l_combined),

  .enable      (dma_axi_inj_enable),

  .arvalid     (inj_axi_arvalid),
  .arready     (inj_axi_arready),
  .araddr      (inj_axi_araddr),
  .arid        (inj_axi_arid),
  .arlen       (inj_axi_arlen),
  .arburst     (inj_axi_arburst),
  .arsize      (inj_axi_arsize),

  .rvalid      (inj_axi_rvalid),
  .rready      (inj_axi_rready),
  .rdata       (inj_axi_rdata),
  .rresp       (inj_axi_rresp),
  .rid         (inj_axi_rid),
  .rlast       (inj_axi_rlast),

  .awvalid     (inj_axi_awvalid),
  .awready     (inj_axi_awready),
  .awaddr      (inj_axi_awaddr),
  .awid        (inj_axi_awid),
  .awlen       (inj_axi_awlen),
  .awburst     (inj_axi_awburst),
  .awsize      (inj_axi_awsize),

  .wdata       (inj_axi_wdata),
  .wstrb       (inj_axi_wstrb),
  .wlast       (inj_axi_wlast),
  .wvalid      (inj_axi_wvalid),
  .wready      (inj_axi_wready),

  .bvalid      (inj_axi_bvalid),
  .bready      (inj_axi_bready),
  .bresp       (inj_axi_bresp),
  .bid         (inj_axi_bid)
);

assign inj_axi_awregion = '0;
assign inj_axi_awlock   = '0;
assign inj_axi_awcache  = '0;
assign inj_axi_awprot   = '0;
assign inj_axi_awqos    = '0;
assign inj_axi_awuser   = '0;

assign inj_axi_arregion = '0;
assign inj_axi_arlock   = '0;
assign inj_axi_arcache  = '0;
assign inj_axi_arprot   = '0;
assign inj_axi_arqos    = '0;
assign inj_axi_aruser   = '0;

// ------------------------------------------------------------------
// Trace log
// ------------------------------------------------------------------

trace_monitor_if  trace();            // Consensus trace
trace_monitor_if  trace_core[3]();    // Individual core trace

// Connect trace signals
assign trace.clk    = core_clk;
assign trace.rst_n  = rst_l_combined;

assign trace.trace_insn      = trace_rv_i_insn_ip;
assign trace.trace_address   = trace_rv_i_address_ip;
assign trace.trace_valid     = trace_rv_i_valid_ip;
assign trace.trace_exception = trace_rv_i_exception_ip;
assign trace.trace_ecause    = trace_rv_i_ecause_ip;
assign trace.trace_interrupt = trace_rv_i_interrupt_ip;
assign trace.trace_tval      = trace_rv_i_tval_ip;

for (genvar i=0; i<3; i++) begin
    assign trace_core[i].clk    = core_clk;
    assign trace_core[i].rst_n  = rst_l;

    assign trace_core[i].trace_insn      = `TMR_COMPLEX.cores[i].veer.trace_rv_i_insn_ip;
    assign trace_core[i].trace_address   = `TMR_COMPLEX.cores[i].veer.trace_rv_i_address_ip;
    assign trace_core[i].trace_valid     = `TMR_COMPLEX.cores[i].veer.trace_rv_i_valid_ip;
    assign trace_core[i].trace_exception = `TMR_COMPLEX.cores[i].veer.trace_rv_i_exception_ip;
    assign trace_core[i].trace_ecause    = `TMR_COMPLEX.cores[i].veer.trace_rv_i_ecause_ip;
    assign trace_core[i].trace_interrupt = `TMR_COMPLEX.cores[i].veer.trace_rv_i_interrupt_ip;
    assign trace_core[i].trace_tval      = `TMR_COMPLEX.cores[i].veer.trace_rv_i_tval_ip;

    assign trace_core[i].gpr_wvalid = `TMR_COMPLEX.cores[i].veer.dec.dec_i0_wen_r;
    assign trace_core[i].gpr_waddr  = `TMR_COMPLEX.cores[i].veer.dec.dec_i0_waddr_r;
    assign trace_core[i].gpr_wdata  = `TMR_COMPLEX.cores[i].veer.dec.dec_i0_wdata_r;

    assign trace_core[i].csr_wvalid = `TMR_COMPLEX.cores[i].veer.dec.dec_csr_wen_r;
    assign trace_core[i].csr_waddr  = `TMR_COMPLEX.cores[i].veer.dec.dec_csr_wraddr_r;
    assign trace_core[i].csr_wdata  = `TMR_COMPLEX.cores[i].veer.dec.dec_csr_wrdata_r;

    assign trace_core[i].nonblock_load_wvalid = `TMR_COMPLEX.cores[i].veer.dec.dec_nonblock_load_wen;
    assign trace_core[i].nonblock_load_waddr  = `TMR_COMPLEX.cores[i].veer.dec.dec_nonblock_load_waddr;
    assign trace_core[i].nonblock_load_wdata  = `TMR_COMPLEX.cores[i].veer.dec.lsu_nonblock_load_data;

    assign trace_core[i].div_wvalid = `TMR_COMPLEX.cores[i].veer.dec.exu_div_wren;
    assign trace_core[i].div_waddr  = `TMR_COMPLEX.cores[i].veer.dec.div_waddr_wb;
    assign trace_core[i].div_wdata  = `TMR_COMPLEX.cores[i].veer.dec.exu_div_result;
end

// For TMR enabled do majority voting. Regular RISC-V trace is already
// majority voted as a part of the TMR complex
begin : trace_tmr
    rvtmr #($bits(trace.gpr_wvalid)) tmr_gpr_wvalid (
        '{`TMR_COMPLEX.cores[0].veer.dec.dec_i0_wen_r,
          `TMR_COMPLEX.cores[1].veer.dec.dec_i0_wen_r,
          `TMR_COMPLEX.cores[2].veer.dec.dec_i0_wen_r},
        trace.gpr_wvalid);

    rvtmr #($bits(trace.gpr_waddr)) tmr_gpr_waddr (
        '{`TMR_COMPLEX.cores[0].veer.dec.dec_i0_waddr_r,
          `TMR_COMPLEX.cores[1].veer.dec.dec_i0_waddr_r,
          `TMR_COMPLEX.cores[2].veer.dec.dec_i0_waddr_r},
        trace.gpr_waddr);

    rvtmr #($bits(trace.gpr_wdata)) tmr_gpr_wdata (
        '{`TMR_COMPLEX.cores[0].veer.dec.dec_i0_wdata_r,
          `TMR_COMPLEX.cores[1].veer.dec.dec_i0_wdata_r,
          `TMR_COMPLEX.cores[2].veer.dec.dec_i0_wdata_r},
        trace.gpr_wdata);

    rvtmr #($bits(trace.csr_wvalid)) tmr_csr_wvalid (
        '{`TMR_COMPLEX.cores[0].veer.dec.dec_csr_wen_r,
          `TMR_COMPLEX.cores[1].veer.dec.dec_csr_wen_r,
          `TMR_COMPLEX.cores[2].veer.dec.dec_csr_wen_r},
        trace.csr_wvalid);

    rvtmr #($bits(trace.csr_waddr)) tmr_csr_waddr  (
        '{`TMR_COMPLEX.cores[0].veer.dec.dec_csr_wraddr_r,
          `TMR_COMPLEX.cores[1].veer.dec.dec_csr_wraddr_r,
          `TMR_COMPLEX.cores[2].veer.dec.dec_csr_wraddr_r},
        trace.csr_waddr);

    rvtmr #($bits(trace.csr_wdata)) tmr_csr_wdata  (
        '{`TMR_COMPLEX.cores[0].veer.dec.dec_csr_wrdata_r,
          `TMR_COMPLEX.cores[1].veer.dec.dec_csr_wrdata_r,
          `TMR_COMPLEX.cores[2].veer.dec.dec_csr_wrdata_r},
        trace.csr_wdata);

    rvtmr #($bits(trace.nonblock_load_wvalid)) tmr_nonblock_load_wvalid (
        '{`TMR_COMPLEX.cores[0].veer.dec.dec_nonblock_load_wen,
          `TMR_COMPLEX.cores[1].veer.dec.dec_nonblock_load_wen,
          `TMR_COMPLEX.cores[2].veer.dec.dec_nonblock_load_wen},
        trace.nonblock_load_wvalid);

    rvtmr #($bits(trace.nonblock_load_waddr)) tmr_nonblock_load_waddr  (
        '{`TMR_COMPLEX.cores[0].veer.dec.dec_nonblock_load_waddr,
          `TMR_COMPLEX.cores[1].veer.dec.dec_nonblock_load_waddr,
          `TMR_COMPLEX.cores[2].veer.dec.dec_nonblock_load_waddr},
        trace.nonblock_load_waddr);

    rvtmr #($bits(trace.nonblock_load_wdata)) tmr_nonblock_load_wdata  (
        '{`TMR_COMPLEX.cores[0].veer.dec.lsu_nonblock_load_data,
          `TMR_COMPLEX.cores[1].veer.dec.lsu_nonblock_load_data,
          `TMR_COMPLEX.cores[2].veer.dec.lsu_nonblock_load_data},
        trace.nonblock_load_wdata);

    rvtmr #($bits(trace.div_wvalid)) tmr_div_wvalid ('{`TMR_COMPLEX.cores[0].veer.dec.exu_div_wren,   `TMR_COMPLEX.cores[1].veer.dec.exu_div_wren,   `TMR_COMPLEX.cores[2].veer.dec.exu_div_wren},   trace.div_wvalid);
    rvtmr #($bits(trace.div_waddr))  tmr_div_waddr  ('{`TMR_COMPLEX.cores[0].veer.dec.div_waddr_wb,   `TMR_COMPLEX.cores[1].veer.dec.div_waddr_wb,   `TMR_COMPLEX.cores[2].veer.dec.div_waddr_wb},   trace.div_waddr);
    rvtmr #($bits(trace.div_wdata))  tmr_div_wdata  ('{`TMR_COMPLEX.cores[0].veer.dec.exu_div_result, `TMR_COMPLEX.cores[1].veer.dec.exu_div_result, `TMR_COMPLEX.cores[2].veer.dec.exu_div_result}, trace.div_wdata);
end

TraceMonitor trace_monitor;
TraceMonitor trace_monitor_core[3];

initial begin
    trace_monitor = new(trace, "exec.log", "trace_port.csv");
    trace_monitor_core[0] = new(trace_core[0], "exec0.log", "trace_port0.csv");
    trace_monitor_core[1] = new(trace_core[1], "exec1.log", "trace_port1.csv");
    trace_monitor_core[2] = new(trace_core[2], "exec2.log", "trace_port2.csv");
end

// ------------------------------------------------------------------
// Mailbox
// ------------------------------------------------------------------
localparam [31:0] mem_mailbox = 32'hD0580000;

logic         mailbox_write;
logic [63:0]  mailbox_data;

`ifdef RV_BUILD_AHB_LITE
  always_ff @(posedge core_clk)
    mailbox_write <= lmem.HSEL && lmem.HREADY && lmem.HADDR == mem_mailbox && rst_l_combined;
  assign mailbox_data  = lmem.HWDATA;
`endif

`ifdef RV_BUILD_AXI4
  logic [31:0] mailbox_addr_q [$];
  logic [63:0] mailbox_data_q [$];

  always @(posedge core_clk) begin
    mailbox_write <= 1'b0;
    if (rst_l_combined) begin
      if (lmem.awvalid && lmem.awready) mailbox_addr_q.push_back(lmem.awaddr);
      if (lmem.wvalid  && lmem.wready ) mailbox_data_q.push_back(lmem.wdata);

      if (mailbox_addr_q.size() > 0 && mailbox_data_q.size() > 0) begin
        mailbox_data  <= mailbox_data_q.pop_front();
        mailbox_write <= mailbox_addr_q.pop_front() == mem_mailbox;
      end
    end else begin
      mailbox_addr_q.delete();
      mailbox_data_q.delete();
    end
  end
`endif

// Console
integer console_fd;
logic   console_lf;

initial begin
  console_fd = $fopen("console.log", "w");
  console_lf = '1;
end

always @(negedge core_clk) begin
  if (mailbox_write && mailbox_data[7:0] > 8'h05 && mailbox_data[7:0] < 8'h7F) begin
    if (console_lf) begin
      $fwrite(console_fd,"[%0t] %c", $time, mailbox_data[7:0]);
      $write("[%0t] %c", $time, mailbox_data[7:0]);
    end else begin
      $fwrite(console_fd,"%c", mailbox_data[7:0]);
      $write("%c", mailbox_data[7:0]);
    end
    console_lf <= (mailbox_data[7:0] == 8'h0A);
  end
end

// Recovery setup
always @(negedge core_clk) begin
  if (mailbox_write && mailbox_data[7:0] == 8'hB0) begin
    case (mailbox_data[9:8])
      1: force `TMR_COMPLEX.tmr_fault_q[0] = el2_mubi_pkg::El2MuBiTrue;
      2: force `TMR_COMPLEX.tmr_fault_q[1] = el2_mubi_pkg::El2MuBiTrue;
      3: force `TMR_COMPLEX.tmr_fault_q[2] = el2_mubi_pkg::El2MuBiTrue;
      default: begin end
    endcase
    repeat (3) @(posedge core_clk);
    release `TMR_COMPLEX.tmr_fault_q[0];
    release `TMR_COMPLEX.tmr_fault_q[1];
    release `TMR_COMPLEX.tmr_fault_q[2];
  end
end

always @(negedge core_clk) begin
  if (mailbox_write && mailbox_data[7:0] == 8'hB1) begin
    case (mailbox_data[8])
      0: begin end
      1: begin
        force `TMR_COMPLEX.fsm_external_flag = el2_mubi_pkg::El2MuBiTrue;
        wait (`TMR_COMPLEX.tmr_fault_clr == el2_mubi_pkg::El2MuBiTrue);
        release `TMR_COMPLEX.fsm_external_flag;
      end
      default: begin end
    endcase
  end
end

always @(negedge core_clk) begin
  if (mailbox_write && mailbox_data[7:0] == 8'hB2) begin
    $display("[%0t] Waiting for recovery pending to deassert", $time);
    wait (tmr_recovery_pending == el2_mubi_pkg::El2MuBiFalse);
    $display("[%0t] Initiate manual recovery sequence", $time);
    tmr_recovery_init <= el2_mubi_pkg::El2MuBiTrue;
    wait ((`TMR_COMPLEX.tmr_fault_clr == el2_mubi_pkg::El2MuBiTrue) || (tmr_recovery_fault == el2_mubi_pkg::El2MuBiTrue));
    $display("[%0t] Disable manual recovery sequence", $time);
    tmr_recovery_init <= el2_mubi_pkg::El2MuBiFalse;
  end
end

for (genvar i = 1; i < 32; i++) begin
  always @(negedge core_clk) begin
    if (mailbox_write && mailbox_data[7:0] == 8'hB3 && mailbox_data[15:8] == i) begin
      `VEER0.dec.arf.gpr[i].gprff.gen_ff.genblock.dff.dout = $urandom();
      `VEER1.dec.arf.gpr[i].gprff.gen_ff.genblock.dff.dout = $urandom();
      `VEER2.dec.arf.gpr[i].gprff.gen_ff.genblock.dff.dout = $urandom();
    end
  end
end

for (genvar j = 0; j < 3; j++) begin
  for (genvar i = 1; i < 32; i++) begin
    always @(negedge core_clk) begin
      if (mailbox_write && mailbox_data[7:0] == 8'hB4 && mailbox_data[15:8] == i && mailbox_data[23:16] == j) begin
        `TMR_COMPLEX.cores[j].veer.dec.arf.gpr[i].gprff.gen_ff.genblock.dff.dout = $urandom();
      end
    end
  end
end

// TMR Recovery Count register
// Must be in sync with tmr.c test
localparam bit [31:0] TMR_CNT_ADDR= 32'hD058_0100;

logic [31:0] tmr_cnt_reg;
logic        tmr_recovery_pending_q;

initial begin
  tmr_recovery_init = El2MuBiFalse;
  tmr_cnt_reg = '0;
  tmr_recovery_pending_q = '0;
end

always @(posedge core_clk) begin
  tmr_recovery_pending_q <= tmr_recovery_pending;

  if (tmr_recovery_pending_q & ~tmr_recovery_pending)
    tmr_cnt_reg <= tmr_cnt_reg + 1;
end

always @(posedge core_clk) begin
    lmem.mem[TMR_CNT_ADDR + 0] = tmr_cnt_reg[ 7: 0];
    lmem.mem[TMR_CNT_ADDR + 1] = tmr_cnt_reg[15: 8];
    lmem.mem[TMR_CNT_ADDR + 2] = tmr_cnt_reg[23:16];
    lmem.mem[TMR_CNT_ADDR + 3] = tmr_cnt_reg[31:24];
end

// TMR Active cores register
// Must be in sync with tmr_err_detect.c test
localparam bit [31:0] TMR_ACT_ADDR= 32'hD058_0104;
always @(posedge core_clk) begin
    lmem.mem[TMR_ACT_ADDR + 0] = {5'b0, mubi_check_true(core_active_2), mubi_check_true(core_active_1), mubi_check_true(core_active_0)};
    lmem.mem[TMR_ACT_ADDR + 1] = '0;
    lmem.mem[TMR_ACT_ADDR + 2] = '0;
    lmem.mem[TMR_ACT_ADDR + 3] = '0;
end

// End of test monitor
int expect_fatal, got_fatal;
std::process veer_upset_thread, tmr_upset_thread;
always @(negedge core_clk) begin
  if (mailbox_write && (mailbox_data[7:0] == 8'hFF)) begin
    $display("[%0t] TEST_PASSED",$time);
    $display("[%0t] \nFinished : minstret = %0d, mcycle = %0d",$time, `DEC.tlu.minstretl[31:0],`DEC.tlu.mcyclel[31:0]);
    $display("[%0t] See \"exec.log\" for execution trace with register updates..\n",$time);
    if (veer_upset_thread != null && veer_upset_thread.status() != process::FINISHED)
      veer_upset_thread.kill();
    if (tmr_upset_thread != null && tmr_upset_thread.status() != process::FINISHED)
      tmr_upset_thread.kill();
    // OpenOCD test breaks if simulation closes the TCP connection first.
    // This delay allows OpenOCD to close the connection before the #finish.
    #15000;
    if (expect_fatal & !got_fatal)
      $fatal(0, "Test passed but TMR did not detect expected fatal error");
    else
      $finish;
  end
  else if(mailbox_write && mailbox_data[7:0] == 8'h01) begin
    $display("[%0t] TEST_FAILED",$time);
    `ifdef TB_SILENT_FAIL
        $finish;
    `else
        $fatal;
    `endif // TB_SILENT_FAIL
  end
end

// System control commands
// TODO
assign extintsrc_req = '0;
assign nmi_int       = '0;
assign timer_int     = '0;
assign soft_int      = '0;

// ------------------------------------------------------------------
// TMR control and monitoring
// ------------------------------------------------------------------

el2_mubi_t tmr_fatal_r;
el2_mubi_t tmr_recovery_pending_r;
el2_mubi_t tmr_recovery_fault_r;
el2_mubi_t tmr_core_fault_r[3];

// Reset the whole TMR complex on a fatal fault

initial begin
  rst_l_cmd = 8'hFF;
end

always @(posedge core_clk or negedge rst_l) begin
    if (!rst_l) begin
        rst_l_cmd <= '0;
    end else begin
        if (mubi_check_true(tmr_fatal)) begin
            rst_l_cmd <= '0;
            got_fatal = 1;
            $display("[%0t] TMR fatal fault! Resetting", $time);
        end else begin
            rst_l_cmd <= (rst_l_cmd << 1) | 1'b1;
        end
    end
end

// Control which cores of the TMR complex are active via plusargs
initial begin
    bit active;

    core_active_0 = el2_mubi_pkg::El2MuBiTrue;
    core_active_1 = el2_mubi_pkg::El2MuBiTrue;
    core_active_2 = el2_mubi_pkg::El2MuBiTrue;

    if ($value$plusargs("core_active_0=%d", active)) begin
        core_active_0 = mubi_from_bool(active);
    end
    if ($value$plusargs("core_active_1=%d", active)) begin
        core_active_1 = mubi_from_bool(active);
    end
    if ($value$plusargs("core_active_2=%d", active)) begin
        core_active_2 = mubi_from_bool(active);
    end

    $display("TMR core 0 %s", mubi_check_true(core_active_0) ? "active" : "inactive");
    $display("TMR core 1 %s", mubi_check_true(core_active_1) ? "active" : "inactive");
    $display("TMR core 2 %s", mubi_check_true(core_active_2) ? "active" : "inactive");

    // Check
    if (!mubi_check_true(core_active_0) &&
        !mubi_check_true(core_active_1) &&
        !mubi_check_true(core_active_2))
    begin
        $display("At least one core of the TMR complex must be active");
        $fatal();
    end
end

// Monitor TMR status
always @(posedge core_clk or negedge rst_l_combined) begin
    if (!rst_l_combined) begin
        tmr_fatal_r            <= El2MuBiFalse;
        tmr_recovery_pending_r <= El2MuBiFalse;
        tmr_recovery_fault_r   <= El2MuBiFalse;
        tmr_core_fault_r       <= '{default: El2MuBiFalse};
    end else begin

        if (init_done) begin
          // Core status
          for (int i=0; i<3; i++) begin
              if (tmr_core_fault_r[i] != tmr_core_fault[i]) begin
                  if (mubi_check_true(mubi_check_invalid(tmr_core_fault[i]))) begin
                      $display("[%0t] tmr_core_fault[%0d] has invalid value! (0b%b)", $time, i, tmr_core_fault[i]);
                  end else if (mubi_check_true(tmr_core_fault[i])) begin
                      $display("[%0t] Core %0d failed", $time, i);
                  end
              end
          end

          // Recovery state
          if (tmr_recovery_pending_r != tmr_recovery_pending) begin
              if (mubi_check_true(mubi_check_invalid(tmr_recovery_pending))) begin
                  $display("[%0t] tmr_recovery_pending has invalid value! (0b%b)", $time, tmr_recovery_pending);
              end else begin
                  if (mubi_check_true(tmr_recovery_pending) && !mubi_check_true(tmr_fatal)) begin
                      recovery_time_start = $time;
                      $display("[%0t] TMR recovery started", recovery_time_start);
                  end
                  if (mubi_check_false(tmr_recovery_pending)) begin
                      recovery_time_end = $time;
                      $display("[%0t] TMR recovery finished", recovery_time_end);
                      recovery_time_elapsed = recovery_time_end - recovery_time_start;
                      $display("[%0t] of TMR recovery time", recovery_time_elapsed);
                  end
              end
          end
        end

        tmr_fatal_r            <= tmr_fatal;
        tmr_recovery_pending_r <= tmr_recovery_pending;
        tmr_recovery_fault_r   <= tmr_recovery_fault;
        tmr_core_fault_r       <= tmr_core_fault;
    end
end

// ------------------------------------------------------------------
// Memory preload
// ------------------------------------------------------------------

`include "ccm_macros.svh"

initial begin
    string hex_file = "program.hex";
    $value$plusargs("hex=%s", hex_file);

    $dumpfile("dump.vcd");
    $dumpvars(0, tb_top);

    $display("Loading program from '%s'", hex_file);
    $readmemh(hex_file, lmem.mem);
    $readmemh(hex_file, imem.mem);
    preload_dccm();
    preload_iccm();
    wait (rst_l_combined === 1'b1);
    forever begin
      wait (rst_l_combined === 1'b0);
        $display("Loading program from '%s'", hex_file);
        $readmemh(hex_file, lmem.mem);
        $readmemh(hex_file, imem.mem);
        preload_dccm();
        preload_iccm();
      wait (rst_l_combined === 1'b1);
    end
end

// ============================================================================
// Quick and dirty TMR test ///////////////////////////////////////////////////
//
// Randomly injects upsets to core GPRs. To enable run simulation with
// "+upsets" plusarg. Upset intervals are counted in clock cycles.


task veer_upsetter();

  integer delay = 150; // Fixed delay to the first upset
  integer which_cpu;
  integer which_reg;

  which_cpu = '0;

  $display("Upsetter running...");

  // Always upset the same CPU until a recovery gets triggered and finishes
  fork begin
    bit pending = '0;
    forever begin
      @(posedge core_clk)
      // Skip upsetting inactive cores
      while (1) begin
        if (which_cpu == 0 && mubi_check_true(core_active_0)) break;
        if (which_cpu == 1 && mubi_check_true(core_active_1)) break;
        if (which_cpu == 2 && mubi_check_true(core_active_2)) break;
        which_cpu = (which_cpu + 1) % 3;
      end
      if (pending && mubi_check_false(tmr_recovery_pending)) begin
        which_cpu = (which_cpu + 1) % 3;
      end
      pending = mubi_check_true(tmr_recovery_pending);
    end
  end
  join_none

  // Generate and inject upsets
  forever begin

    repeat (delay) @(posedge core_clk);
    delay = 10000 + $urandom() % 5000;

    // Wait for any pending recovery to complete
    do @(posedge core_clk); while (mubi_check_true(tmr_recovery_pending));

    which_reg = 1 + $urandom() % 31;
    $display("[%0t] VeeR SEU! core:%0d, gpr:x%0d", $time, which_cpu, which_reg);
    if (which_cpu == 0) begin
      if (which_reg ==  1) `VEER0.dec.arf.gpr[ 1].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  2) `VEER0.dec.arf.gpr[ 2].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  3) `VEER0.dec.arf.gpr[ 3].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  4) `VEER0.dec.arf.gpr[ 4].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  5) `VEER0.dec.arf.gpr[ 5].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  6) `VEER0.dec.arf.gpr[ 6].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  7) `VEER0.dec.arf.gpr[ 7].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  8) `VEER0.dec.arf.gpr[ 8].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  9) `VEER0.dec.arf.gpr[ 9].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 10) `VEER0.dec.arf.gpr[10].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 11) `VEER0.dec.arf.gpr[11].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 12) `VEER0.dec.arf.gpr[12].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 13) `VEER0.dec.arf.gpr[13].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 14) `VEER0.dec.arf.gpr[14].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 15) `VEER0.dec.arf.gpr[15].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 16) `VEER0.dec.arf.gpr[16].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 17) `VEER0.dec.arf.gpr[17].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 18) `VEER0.dec.arf.gpr[18].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 19) `VEER0.dec.arf.gpr[19].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 20) `VEER0.dec.arf.gpr[20].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 21) `VEER0.dec.arf.gpr[21].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 22) `VEER0.dec.arf.gpr[22].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 23) `VEER0.dec.arf.gpr[23].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 24) `VEER0.dec.arf.gpr[24].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 25) `VEER0.dec.arf.gpr[25].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 26) `VEER0.dec.arf.gpr[26].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 27) `VEER0.dec.arf.gpr[27].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 28) `VEER0.dec.arf.gpr[28].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 29) `VEER0.dec.arf.gpr[29].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 30) `VEER0.dec.arf.gpr[30].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 31) `VEER0.dec.arf.gpr[31].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
    end

    if (which_cpu == 1) begin
      if (which_reg ==  1) `VEER1.dec.arf.gpr[ 1].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  2) `VEER1.dec.arf.gpr[ 2].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  3) `VEER1.dec.arf.gpr[ 3].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  4) `VEER1.dec.arf.gpr[ 4].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  5) `VEER1.dec.arf.gpr[ 5].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  6) `VEER1.dec.arf.gpr[ 6].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  7) `VEER1.dec.arf.gpr[ 7].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  8) `VEER1.dec.arf.gpr[ 8].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  9) `VEER1.dec.arf.gpr[ 9].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 10) `VEER1.dec.arf.gpr[10].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 11) `VEER1.dec.arf.gpr[11].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 12) `VEER1.dec.arf.gpr[12].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 13) `VEER1.dec.arf.gpr[13].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 14) `VEER1.dec.arf.gpr[14].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 15) `VEER1.dec.arf.gpr[15].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 16) `VEER1.dec.arf.gpr[16].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 17) `VEER1.dec.arf.gpr[17].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 18) `VEER1.dec.arf.gpr[18].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 19) `VEER1.dec.arf.gpr[19].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 20) `VEER1.dec.arf.gpr[20].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 21) `VEER1.dec.arf.gpr[21].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 22) `VEER1.dec.arf.gpr[22].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 23) `VEER1.dec.arf.gpr[23].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 24) `VEER1.dec.arf.gpr[24].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 25) `VEER1.dec.arf.gpr[25].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 26) `VEER1.dec.arf.gpr[26].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 27) `VEER1.dec.arf.gpr[27].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 28) `VEER1.dec.arf.gpr[28].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 29) `VEER1.dec.arf.gpr[29].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 30) `VEER1.dec.arf.gpr[30].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 31) `VEER1.dec.arf.gpr[31].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
    end

    if (which_cpu == 2) begin
      if (which_reg ==  1) `VEER2.dec.arf.gpr[ 1].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  2) `VEER2.dec.arf.gpr[ 2].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  3) `VEER2.dec.arf.gpr[ 3].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  4) `VEER2.dec.arf.gpr[ 4].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  5) `VEER2.dec.arf.gpr[ 5].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  6) `VEER2.dec.arf.gpr[ 6].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  7) `VEER2.dec.arf.gpr[ 7].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  8) `VEER2.dec.arf.gpr[ 8].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg ==  9) `VEER2.dec.arf.gpr[ 9].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 10) `VEER2.dec.arf.gpr[10].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 11) `VEER2.dec.arf.gpr[11].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 12) `VEER2.dec.arf.gpr[12].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 13) `VEER2.dec.arf.gpr[13].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 14) `VEER2.dec.arf.gpr[14].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 15) `VEER2.dec.arf.gpr[15].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 16) `VEER2.dec.arf.gpr[16].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 17) `VEER2.dec.arf.gpr[17].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 18) `VEER2.dec.arf.gpr[18].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 19) `VEER2.dec.arf.gpr[19].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 20) `VEER2.dec.arf.gpr[20].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 21) `VEER2.dec.arf.gpr[21].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 22) `VEER2.dec.arf.gpr[22].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 23) `VEER2.dec.arf.gpr[23].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 24) `VEER2.dec.arf.gpr[24].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 25) `VEER2.dec.arf.gpr[25].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 26) `VEER2.dec.arf.gpr[26].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 27) `VEER2.dec.arf.gpr[27].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 28) `VEER2.dec.arf.gpr[28].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 29) `VEER2.dec.arf.gpr[29].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 30) `VEER2.dec.arf.gpr[30].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
      if (which_reg == 31) `VEER2.dec.arf.gpr[31].gprff.gen_ff.genblock.dff.dout = 'hDEADBEEF;
    end

  end
endtask

int tmr_fsm_state [logic [8:0]] = '{
   0: el2_tmr_pkg::IDLE,
   1: el2_tmr_pkg::HALT_CORES,
   2: el2_tmr_pkg::READ_REG,
   3: el2_tmr_pkg::SET_FLAG_RD,
   4: el2_tmr_pkg::RESET_CPU,
   5: el2_tmr_pkg::SET_FLAG_CC,
   6: el2_tmr_pkg::WRITE_REG,
   7: el2_tmr_pkg::SET_FLAG_SR,
   8: el2_tmr_pkg::RESTART_CPU,
   9: el2_tmr_pkg::SET_FLAG_CR,
  10: el2_tmr_pkg::CLEAR_FLAG_ERR,
  11: el2_tmr_pkg::CLEAR_FLAG_RD,
  12: el2_tmr_pkg::CLEAR_FLAG_CC,
  13: el2_tmr_pkg::CLEAR_FLAG_SR,
  14: el2_tmr_pkg::CLEAR_FLAG_CR
};

task tmr_upsetter(int fault_id, int fsm_state);
  @(posedge rst_l);

  if (!(fsm_state inside {-1, ['d0:'d14]})) begin
    $fatal("fsm_state is out of legal range [-1 (random), 0:14], got: %0d", fsm_state);
  end

`ifndef RV_USER_MODE
  if (fault_id inside {['d221:'d225]}) begin
    $display("Selected User Mode CSR in Non-User Mode build, skipping test.");
    $finish;
  end
`endif

  if (fault_id > 254) begin
    $fatal(0, "Selected fault ID (%0d) is too high, should not exceed 254.", fault_id);
  end

  // Some signal faults must be injected in certain states to make injection reasonable
  if (fsm_state == -1) begin
    case (fault_id) inside
`ifdef RV_USER_MODE
      ['d82:'d225]: begin  // {csr|gpr}_recovery_storage_ff
`else
      ['d82:'d220]: begin  // {csr|gpr}_recovery_storage_ff
`endif
        inject_fault(fault_id, el2_tmr_pkg::READ_REG);
        inject_fault(fault_id, el2_tmr_pkg::WRITE_REG);
      end
      ['d226:'d228]: begin  // pc_recovery_storage_ff, pause_counter_storage_ff, pause_state_storage_ff
        fsm_state = $urandom_range(3, 14); // state after READ_REG
        inject_fault(fault_id, tmr_fsm_state[fsm_state]);
      end
      'd241: begin  // fsm_state_ff
        inject_fault(fault_id, el2_tmr_pkg::IDLE);
        inject_fault(fault_id, el2_tmr_pkg::HALT_CORES);
        inject_fault(fault_id, el2_tmr_pkg::READ_REG);
        inject_fault(fault_id, el2_tmr_pkg::SET_FLAG_RD);
        inject_fault(fault_id, el2_tmr_pkg::RESET_CPU);
        inject_fault(fault_id, el2_tmr_pkg::SET_FLAG_CC);
        inject_fault(fault_id, el2_tmr_pkg::WRITE_REG);
        inject_fault(fault_id, el2_tmr_pkg::SET_FLAG_SR);
        inject_fault(fault_id, el2_tmr_pkg::RESTART_CPU);
        inject_fault(fault_id, el2_tmr_pkg::SET_FLAG_CR);
        inject_fault(fault_id, el2_tmr_pkg::CLEAR_FLAG_ERR);
        inject_fault(fault_id, el2_tmr_pkg::CLEAR_FLAG_RD);
        inject_fault(fault_id, el2_tmr_pkg::CLEAR_FLAG_CC);
        inject_fault(fault_id, el2_tmr_pkg::CLEAR_FLAG_SR);
        inject_fault(fault_id, el2_tmr_pkg::CLEAR_FLAG_CR);
      end
      'd251: begin // sync_rst_l_ff - recoverable
        inject_fault(fault_id, el2_tmr_pkg::RESET_CPU);
      end
      default: begin
        $display("No custom injection behavior, randomizing FSM state.");
        inject_fault(fault_id, tmr_fsm_state[$urandom_range(0, 14)]);
      end
    endcase
  end else inject_fault(fault_id, tmr_fsm_state[fsm_state]);
endtask

task inject_fault(int fault_id, logic [8:0] fsm_state);
  int rand_bit;

  while (`TMR_COMPLEX.el2_tmr_recovery_fsm_u.recovery_state != fsm_state) begin
    @(negedge core_clk);
  end

  case (fault_id)
    `include "tmr_fault_targets.svh"
    default: $fatal(0, "Unknown fault id %0d", fault_id);
  endcase
endtask

task ext_tmr_trig();
  integer delay;

  forever begin
    $display("[%0t] Deasserting manual TMR trigger", $time);
    if (mubi_check_true(tmr_recovery_init))
      tmr_recovery_init = el2_mubi_pkg::El2MuBiFalse;

    @(posedge core_clk);

    if (mubi_check_false(tmr_recovery_pending)) begin
      // Get a random delay so the external trigger is issued with a test
      // program is running
      delay = 10000 + $urandom() % 5000;
      repeat (delay) @(posedge core_clk);

      $display("[%0t] Asserting manual TMR trigger", $time);
      tmr_recovery_init = el2_mubi_pkg::El2MuBiTrue;
      while (mubi_check_false(tmr_recovery_pending)) @(posedge core_clk);

      // Deassert external trigger during recovery sequence
      // Make sure it happens while the recovery is still ongoing
      // In most tests recovery takes around 400 cycles
      delay = $urandom() % 200;
      repeat (delay) @(posedge core_clk);
    end
  end
endtask

initial begin
  if ($test$plusargs("veer_upsets")) begin
    fork
      begin
        veer_upset_thread = process::self();
        veer_upsetter();
      end
    join_none
  end

  if ($test$plusargs("tmr_upsets")) begin
    int fault_id, fault_fsm_state;
    if ($value$plusargs("fault_id=%d", fault_id)) begin
      if (!($value$plusargs("fault_fsm_state=%d", fault_fsm_state)))
        fault_fsm_state = -1;

      fork
        begin
          tmr_upset_thread = process::self();
          tmr_upsetter(fault_id, fault_fsm_state);
        end
      join_none
    end
  end

  if ($test$plusargs("expect_fatal")) begin
    expect_fatal = 1;
  end

  if ($test$plusargs("ext_tmr_trig")) begin
    fork
      ext_tmr_trig();
    join_none
  end
end

`ifdef FAULT_INJECTION_ENABLE
  Faultergeist fi(`FAULT_CAMPAIGN_FILE);
`endif

endmodule

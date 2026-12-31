// SPDX-License-Identifier: Apache-2.0
// Copyright 2019 Western Digital Corporation or its affiliates.
// Copyright (c) 2024 Antmicro <www.antmicro.com>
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

module tb_top
    import tb_top_pkg::*, el2_pkg::*;
#(
    parameter int MAX_CYCLES = 2_000_000,
    // HALF_PERIOD is passed at compile time in picoseconds.
    parameter int HALF_PERIOD = 2500,
    `include "el2_param.vh"
);
`ifdef GATELEVEL_DUT
    `ifdef GATELEVEL_TRACE_SAIF
        /*verilator tracing_off*/
    `endif
`endif
    localparam real HALF_NS = HALF_PERIOD / 1000.0;  // HALF_PERIOD is in ps

    logic core_clk, rst_l;
    logic [31:0] mem_signature_begin, mem_signature_end, mem_mailbox;
    logic i_cpu_halt_req, o_cpu_halt_ack, o_cpu_halt_status;
    logic i_cpu_run_req, o_cpu_run_ack;
    logic mpc_debug_halt_req, mpc_debug_halt_ack;
    logic mpc_debug_run_req, mpc_debug_run_ack;
    logic o_debug_mode_status;
    logic lsu_bus_clk_en;
`ifdef RV_LOCKSTEP_ENABLE
    logic [31:0] shadow_core_trace_rv_i_insn_ip;
    logic [31:0] shadow_core_trace_rv_i_address_ip;
    logic shadow_core_trace_rv_i_valid_ip;
    logic shadow_core_trace_rv_i_exception_ip;
    logic [4:0] shadow_core_trace_rv_i_ecause_ip;
    logic shadow_core_trace_rv_i_interrupt_ip;
    logic [31:0] shadow_core_trace_rv_i_tval_ip;
    el2_mubi_pkg::el2_mubi_t disable_corruption_detection_i;
    el2_mubi_pkg::el2_mubi_t lockstep_err_injection_en_i;
    el2_mubi_pkg::el2_mubi_t corruption_detected_o;
`endif // RV_LOCKSTEP_ENABLE

`ifdef RV_BUILD_AHB_LITE
    logic                       lmem_hsel;
    logic        [31:0]         lmem_haddr;
    logic        [2:0]          lmem_hburst;
    logic                       lmem_hmastlock;
    logic        [3:0]          lmem_hprot;
    logic        [2:0]          lmem_hsize;
    logic        [1:0]          lmem_htrans;
    logic                       lmem_hwrite;
    logic                       lmem_hreadyout;
    logic                       lmem_hreadyin;

    logic                       dma_hsel;
    logic        [31:0]         dma_haddr;
    logic        [2:0]          dma_hburst;
    logic                       dma_hmastlock;
    logic        [3:0]          dma_hprot;
    logic        [2:0]          dma_hsize;
    logic        [1:0]          dma_htrans;
    logic                       dma_hwrite;
    logic                       dma_hreadyout;
    logic                       dma_hreadyin;
`endif // RV_BUILD_AHB_LITE

    logic                       porst_l;
    logic [pt.PIC_TOTAL_INT:1]  extintsrc_req;
    logic                       nmi_int;
    logic                       timer_int;
    logic                       soft_int;

    logic        [31:0]         reset_vector;
    logic        [31:0]         nmi_vector;
    logic        [31:1]         jtag_id;

    logic        [31:0]         ic_haddr        ;
    logic        [2:0]          ic_hburst       ;
    logic                       ic_hmastlock    ;
    logic        [3:0]          ic_hprot        ;
    logic        [2:0]          ic_hsize        ;
    logic        [1:0]          ic_htrans       ;
    logic                       ic_hwrite       ;
    logic        [63:0]         ic_hrdata       ;
    logic                       ic_hready       ;
    logic                       ic_hresp        ;

    logic        [31:0]         lsu_haddr       ;
    logic        [2:0]          lsu_hburst      ;
    logic                       lsu_hmastlock   ;
    logic        [3:0]          lsu_hprot       ;
    logic        [2:0]          lsu_hsize       ;
    logic        [1:0]          lsu_htrans      ;
    logic                       lsu_hwrite      ;
    logic        [63:0]         lsu_hrdata      ;
    logic        [63:0]         lsu_hwdata      ;
    logic                       lsu_hready      ;
    logic                       lsu_hresp       ;

    logic        [31:0]         mux_haddr       ;
    logic        [2:0]          mux_hburst      ;
    logic                       mux_hmastlock   ;
    logic        [3:0]          mux_hprot       ;
    logic        [2:0]          mux_hsize       ;
    logic        [1:0]          mux_htrans      ;
    logic                       mux_hwrite      ;
    logic                       mux_hsel        ;
    logic        [63:0]         mux_hrdata      ;
    logic        [63:0]         mux_hwdata      ;
    logic                       mux_hready      ;
    logic                       mux_hresp       ;
    logic                        mux_hreadyout  ;

    logic        [31:0]         sb_haddr        ;
    logic        [2:0]          sb_hburst       ;
    logic                       sb_hmastlock    ;
    logic        [3:0]          sb_hprot        ;
    logic        [2:0]          sb_hsize        ;
    logic        [1:0]          sb_htrans       ;
    logic                       sb_hwrite       ;

    logic        [63:0]         sb_hrdata       ;
    logic        [63:0]         sb_hwdata       ;
    logic                       sb_hready       ;
    logic                       sb_hresp        ;

    logic        [31:0]         trace_rv_i_insn_ip;
    logic        [31:0]         trace_rv_i_address_ip;
    logic                       trace_rv_i_valid_ip;
    logic                       trace_rv_i_exception_ip;
    logic        [4:0]          trace_rv_i_ecause_ip;
    logic                       trace_rv_i_interrupt_ip;
    logic        [31:0]         trace_rv_i_tval_ip;



    logic                       jtag_tdo;
    logic                       jtag_tck;
    logic                       jtag_tms;
    logic                       jtag_tdi;
    logic                       jtag_trst_n;

    logic                       mailbox_write;
    logic        [63:0]         mailbox_data;

    logic        [63:0]         lmem_hrdata       ;
    logic        [63:0]         lmem_hwdata       ;
    logic                       lmem_hready       ;
    logic                       lmem_hresp        ;

    logic        [63:0]         dma_hrdata       ;
    logic        [63:0]         dma_hwdata       ;
    logic                       dma_hready       ;
    logic                       dma_hresp        ;

    logic                       mpc_reset_run_req;
    logic                       debug_brkpt_status;

    int                         cycleCnt;
    logic                       mailbox_data_val;

    wire                        lmem_hready_out;
    wire                        dma_hready_out;

    logic [3:0]                 nmi_assert_int;

    logic                       wb_valid;
    logic [4:0]                 wb_dest;
    logic [31:0]                wb_data;

    logic                       wb_csr_valid;
    logic [11:0]                wb_csr_dest;
    logic [31:0]                wb_csr_data;

    logic dmi_core_enable;

    logic [7:0] rst_l_cmd;
    logic       rst_l_combined;
    // Initialize to '1 so porst_l_combined is never X in 4-state sims before
    // rst_l falls at t=5 (porst_l falls earlier at t=1).
    logic [7:0] porst_l_cmd = '1;
    logic       porst_l_combined;

    assign rst_l_combined   = rst_l & (&rst_l_cmd);
    assign porst_l_combined = porst_l & (&porst_l_cmd);

    always_comb dmi_core_enable = ~(o_cpu_halt_status);

   `ifdef RV_OPENOCD_TEST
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
   `else
   assign mux_hsel = 1'b1;
   assign mux_haddr = lsu_haddr;
   assign mux_hwdata = lsu_hwdata;
   assign mux_hwrite = lsu_hwrite;
   assign mux_htrans = lsu_htrans;
   assign mux_hsize = lsu_hsize;

   assign lsu_hresp = mux_hresp;
   assign lsu_hrdata = mux_hrdata;
   assign lsu_hready = mux_hreadyout;
   `endif

`ifdef RV_BUILD_AXI4
   //-------------------------- LSU AXI signals--------------------------
   // AXI Write Channels
   parameter int                RV_MUX_BUS_TAG = (`RV_LSU_BUS_TAG > `RV_SB_BUS_TAG ? `RV_LSU_BUS_TAG : `RV_SB_BUS_TAG) + 1;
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
    wire [2:0]                  dma_axi_awsize;
    wire [2:0]                  dma_axi_awprot;
    wire [7:0]                  dma_axi_awlen;
    wire [1:0]                  dma_axi_awburst;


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
    wire [2:0]                  dma_axi_arsize;
    wire [2:0]                  dma_axi_arprot;
    wire [7:0]                  dma_axi_arlen;
    wire [1:0]                  dma_axi_arburst;

    wire                        dma_axi_rvalid;
    wire                        dma_axi_rready;
    wire [`RV_DMA_BUS_TAG-1:0]  dma_axi_rid;
    wire [63:0]                 dma_axi_rdata;
    wire [1:0]                  dma_axi_rresp;
    wire                        dma_axi_rlast;

    wire                        lmem_axi_arvalid;
    wire                        lmem_axi_arready;

    wire                        lmem_axi_rvalid;
    wire [RV_MUX_BUS_TAG-1:0]   lmem_axi_rid;
    wire [1:0]                  lmem_axi_rresp;
    wire [63:0]                 lmem_axi_rdata;
    wire                        lmem_axi_rlast;
    wire                        lmem_axi_rready;

    wire                        lmem_axi_awvalid;
    wire                        lmem_axi_awready;

    wire                        lmem_axi_wvalid;
    wire                        lmem_axi_wready;

    wire [1:0]                  lmem_axi_bresp;
    wire                        lmem_axi_bvalid;
    wire [RV_MUX_BUS_TAG-1:0]   lmem_axi_bid;
    wire                        lmem_axi_bready;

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

`ifdef RV_OPENOCD_TEST
   axi_crossbar_wrap_2x1 #(
        .ADDR_WIDTH (32),
        .DATA_WIDTH (64),
        .S_ID_WIDTH(RV_MUX_BUS_TAG - 1),
        .M00_ADDR_WIDTH(32)
    ) u_axi_crossbar (
                      .clk(core_clk),
                      .rst(!rst_l_combined),

                      // LSU
                      .s00_axi_arvalid(lsu_axi_arvalid),
                      .s00_axi_arready(lsu_axi_arready),
                      .s00_axi_araddr(lsu_axi_araddr),
                      .s00_axi_arid(lsu_axi_arid),
                      .s00_axi_arlen(lsu_axi_arlen),
                      .s00_axi_arburst(lsu_axi_arburst),
                      .s00_axi_arsize(lsu_axi_arsize),

                      .s00_axi_rvalid(lsu_axi_rvalid),
                      .s00_axi_rready(lsu_axi_rready),
                      .s00_axi_rdata(lsu_axi_rdata),
                      .s00_axi_rresp(lsu_axi_rresp),
                      .s00_axi_rid(lsu_axi_rid),
                      .s00_axi_rlast(lsu_axi_rlast),

                      .s00_axi_awvalid(lsu_axi_awvalid),
                      .s00_axi_awready(lsu_axi_awready),
                      .s00_axi_awaddr(lsu_axi_awaddr),
                      .s00_axi_awid(lsu_axi_awid),
                      .s00_axi_awlen(lsu_axi_awlen),
                      .s00_axi_awburst(lsu_axi_awburst),
                      .s00_axi_awlock(lsu_axi_awlock),
                      .s00_axi_awcache(lsu_axi_awcache),
                      .s00_axi_awprot(lsu_axi_awprot),
                      .s00_axi_awqos(lsu_axi_awqos),
                      .s00_axi_awuser(lsu_axi_awuser),
                      .s00_axi_wlast(lsu_axi_wlast),
                      .s00_axi_wuser(lsu_axi_wuser),
                      .s00_axi_buser(lsu_axi_buser),
                      .s00_axi_arlock(lsu_axi_arlock),
                      .s00_axi_arcache(lsu_axi_arcache),
                      .s00_axi_arprot(lsu_axi_arprot),
                      .s00_axi_arqos(lsu_axi_arqos),
                      .s00_axi_aruser(lsu_axi_aruser),
                      .s00_axi_ruser(lsu_axi_ruser),
                      .s00_axi_awsize(lsu_axi_awsize),

                      .s00_axi_wdata(lsu_axi_wdata),
                      .s00_axi_wstrb(lsu_axi_wstrb),
                      .s00_axi_wvalid(lsu_axi_wvalid),
                      .s00_axi_wready(lsu_axi_wready),

                      .s00_axi_bvalid(lsu_axi_bvalid),
                      .s00_axi_bready(lsu_axi_bready),
                      .s00_axi_bresp(lsu_axi_bresp),
                      .s00_axi_bid(lsu_axi_bid),

                      // SB
                      .s01_axi_arvalid(sb_axi_arvalid),
                      .s01_axi_arready(sb_axi_arready),
                      .s01_axi_araddr(sb_axi_araddr),
                      .s01_axi_arid(sb_axi_arid),
                      .s01_axi_arlen(sb_axi_arlen),
                      .s01_axi_arburst(sb_axi_arburst),
                      .s01_axi_arsize(sb_axi_arsize),

                      .s01_axi_rvalid(sb_axi_rvalid),
                      .s01_axi_rready(sb_axi_rready),
                      .s01_axi_rdata(sb_axi_rdata),
                      .s01_axi_rresp(sb_axi_rresp),
                      .s01_axi_rid(sb_axi_rid),
                      .s01_axi_rlast(sb_axi_rlast),

                      .s01_axi_awvalid(sb_axi_awvalid),
                      .s01_axi_awready(sb_axi_awready),
                      .s01_axi_awaddr(sb_axi_awaddr),
                      .s01_axi_awid(sb_axi_awid),
                      .s01_axi_awlen(sb_axi_awlen),
                      .s01_axi_awburst(sb_axi_awburst),
                      .s01_axi_awlock(sb_axi_awlock),
                      .s01_axi_awcache(sb_axi_awcache),
                      .s01_axi_awprot(sb_axi_awprot),
                      .s01_axi_awqos(sb_axi_awqos),
                      .s01_axi_awuser(sb_axi_awuser),
                      .s01_axi_wlast(sb_axi_wlast),
                      .s01_axi_wuser(sb_axi_wuser),
                      .s01_axi_buser(sb_axi_buser),
                      .s01_axi_arlock(sb_axi_arlock),
                      .s01_axi_arcache(sb_axi_arcache),
                      .s01_axi_arprot(sb_axi_arprot),
                      .s01_axi_arqos(sb_axi_arqos),
                      .s01_axi_aruser(sb_axi_aruser),
                      .s01_axi_ruser(sb_axi_ruser),
                      .s01_axi_awsize(sb_axi_awsize),

                      .s01_axi_wdata(sb_axi_wdata),
                      .s01_axi_wstrb(sb_axi_wstrb),
                      .s01_axi_wvalid(sb_axi_wvalid),
                      .s01_axi_wready(sb_axi_wready),

                      .s01_axi_bvalid(sb_axi_bvalid),
                      .s01_axi_bready(sb_axi_bready),
                      .s01_axi_bresp(sb_axi_bresp),
                      .s01_axi_bid(sb_axi_bid),

                      // Output
                      .m00_axi_arvalid(mux_axi_arvalid),
                      .m00_axi_arready(mux_axi_arready),
                      .m00_axi_araddr(mux_axi_araddr),
                      .m00_axi_arid(mux_axi_arid),
                      .m00_axi_arlen(mux_axi_arlen),
                      .m00_axi_arburst(mux_axi_arburst),
                      .m00_axi_arsize(mux_axi_arsize),

                      .m00_axi_rvalid(mux_axi_rvalid),
                      .m00_axi_rready(mux_axi_rready),
                      .m00_axi_rdata(mux_axi_rdata),
                      .m00_axi_rresp(mux_axi_rresp),
                      .m00_axi_rid(mux_axi_rid),
                      .m00_axi_rlast(mux_axi_rlast),

                      .m00_axi_awvalid(mux_axi_awvalid),
                      .m00_axi_awready(mux_axi_awready),
                      .m00_axi_awaddr(mux_axi_awaddr),
                      .m00_axi_awid(mux_axi_awid),
                      .m00_axi_awlen(mux_axi_awlen),
                      .m00_axi_awburst(mux_axi_awburst),
                      .m00_axi_awlock(mux_axi_awlock),
                      .m00_axi_awcache(mux_axi_awcache),
                      .m00_axi_awprot(mux_axi_awprot),
                      .m00_axi_awqos(mux_axi_awqos),
                      .m00_axi_awuser(mux_axi_awuser),
                      .m00_axi_wlast(mux_axi_wlast),
                      .m00_axi_wuser(mux_axi_wuser),
                      .m00_axi_buser(mux_axi_buser),
                      .m00_axi_arlock(mux_axi_arlock),
                      .m00_axi_arcache(mux_axi_arcache),
                      .m00_axi_arprot(mux_axi_arprot),
                      .m00_axi_arqos(mux_axi_arqos),
                      .m00_axi_aruser(mux_axi_aruser),
                      .m00_axi_ruser(mux_axi_ruser),
                      .m00_axi_awsize(mux_axi_awsize),

                      .m00_axi_wdata(mux_axi_wdata),
                      .m00_axi_wstrb(mux_axi_wstrb),
                      .m00_axi_wvalid(mux_axi_wvalid),
                      .m00_axi_wready(mux_axi_wready),

                      .m00_axi_bvalid(mux_axi_bvalid),
                      .m00_axi_bready(mux_axi_bready),
                      .m00_axi_bresp(mux_axi_bresp),
                      .m00_axi_bid(mux_axi_bid),
                      .m00_axi_awregion(mux_axi_awregion),
                      .m00_axi_arregion(mux_axi_arregion)
    );
`else
   assign mux_axi_arvalid = lsu_axi_arvalid;
   assign lsu_axi_arready = mux_axi_arready;
   assign mux_axi_araddr = lsu_axi_araddr;
   assign mux_axi_arid = lsu_axi_arid;
   assign mux_axi_arlen = lsu_axi_arlen;
   assign mux_axi_arburst = lsu_axi_arburst;
   assign mux_axi_arsize = lsu_axi_arsize;
   assign lsu_axi_rvalid = mux_axi_rvalid;
   assign mux_axi_rready = lsu_axi_rready;
   assign lsu_axi_rdata = mux_axi_rdata;
   assign lsu_axi_rresp = mux_axi_rresp;
   assign lsu_axi_rid = mux_axi_rid;
   assign lsu_axi_rlast = mux_axi_rlast;
   assign mux_axi_awvalid = lsu_axi_awvalid;
   assign lsu_axi_awready = mux_axi_awready;
   assign mux_axi_awaddr = lsu_axi_awaddr;
   assign mux_axi_awid = lsu_axi_awid;
   assign mux_axi_awlen = lsu_axi_awlen;
   assign mux_axi_awburst = lsu_axi_awburst;
   assign mux_axi_awlock = lsu_axi_awlock;
   assign mux_axi_awcache = lsu_axi_awcache;
   assign mux_axi_awprot = lsu_axi_awprot;
   assign mux_axi_awqos = lsu_axi_awqos;
   assign mux_axi_awuser = lsu_axi_awuser;
   assign mux_axi_wlast = lsu_axi_wlast;
   assign mux_axi_wuser = lsu_axi_wuser;
   assign lsu_axi_buser = mux_axi_buser;
   assign mux_axi_arlock = lsu_axi_arlock;
   assign mux_axi_arcache = lsu_axi_arcache;
   assign mux_axi_arprot = lsu_axi_arprot;
   assign mux_axi_arqos = lsu_axi_arqos;
   assign mux_axi_aruser = lsu_axi_aruser;
   assign lsu_axi_ruser = mux_axi_ruser;
   assign mux_axi_awsize = lsu_axi_awsize;
   assign mux_axi_wdata = lsu_axi_wdata;
   assign mux_axi_wstrb = lsu_axi_wstrb;
   assign mux_axi_wvalid = lsu_axi_wvalid;
   assign lsu_axi_wready = mux_axi_wready;
   assign lsu_axi_bvalid = mux_axi_bvalid;
   assign mux_axi_bready = lsu_axi_bready;
   assign lsu_axi_bresp = mux_axi_bresp;
   assign lsu_axi_bid = mux_axi_bid;
   assign mux_axi_awregion = lsu_axi_awregion;
   assign mux_axi_arregion = lsu_axi_arregion;
`endif

`endif
    el2_mem_if el2_mem_export ();

    logic [pt.ICCM_NUM_BANKS-1:0][                   38:0] iccm_bank_wr_fdata;
    logic [pt.ICCM_NUM_BANKS-1:0][                   38:0] iccm_bank_fdout;
    logic [pt.DCCM_NUM_BANKS-1:0][pt.DCCM_FDATA_WIDTH-1:0] dccm_wr_fdata_bank;
    logic [pt.DCCM_NUM_BANKS-1:0][pt.DCCM_FDATA_WIDTH-1:0] dccm_bank_fdout;

    tb_top_pkg::veer_sram_error_injection_mode_t error_injection_mode;
    logic x_sanitizer_en;

`ifdef RV_TRIPLE_MODULAR_REDUNDANCY_ENABLE
`define VEER rvtop_wrapper.rvtop.tmr_complex.cores[0].veer
`else
`define VEER rvtop_wrapper.rvtop.veer
`endif
`ifndef GATELEVEL_DUT
    `define DEC `VEER.dec
`endif

`ifdef RV_BUILD_AHB_LITE
    always_ff @(posedge core_clk)
        mailbox_write <= lmem.HSEL && lmem.HREADY && lmem.HADDR == mem_mailbox && rst_l_combined;
    assign mailbox_data  = lmem.HWDATA;
`endif

`ifdef RV_BUILD_AXI4
    // AW and W may arrive in different cycles (e.g. through the OpenOCD
    // crossbar), so remember a mailbox AW until its W beat arrives.
    logic mailbox_aw_pending;
    always_ff @(posedge core_clk or negedge rst_l_combined) begin
        if (!rst_l_combined)
            mailbox_aw_pending <= 1'b0;
        else if (lmem.wvalid)
            mailbox_aw_pending <= 1'b0;
        else if (lmem.awvalid && lmem.awaddr == mem_mailbox)
            mailbox_aw_pending <= 1'b1;
    end
    assign mailbox_write = lmem.wvalid && rst_l_combined &&
                           (mailbox_aw_pending || (lmem.awvalid && lmem.awaddr == mem_mailbox));
    assign mailbox_data  = lmem.wdata;
`endif

    assign mailbox_data_val = mailbox_data[7:0] > 8'h5 && mailbox_data[7:0] < 8'h7f;

    integer fd;
    logic next_dbus_error;
    logic next_ibus_error;
`ifndef TB_ICACHE_FAULT_INJ
    logic next_ic_error;
    logic next_ic_addr_error;
    logic next_ic_hit_error;
    logic next_ic_tag_error;
`endif
    logic [1:0] iccm_dma_32b_rd_mode;
    logic inject_veer_in_dist, inject_lockstep_in_dist;
    logic clear_inject_in_dist;
    logic [8:0] inject_veer_in_dist_no, inject_lockstep_in_dist_no;
    bit   at_newline = 1'b1;

`ifdef RV_DCCM_WR_READBACK
    // =========================================================================
    // DCCM Write-Readback Verification Mailbox & DMI Protocol (#512)
    // =========================================================================
    // Firmware communicates with `tb_top.sv` by writing a 32-bit word to `tohost`:
    //   - Bits [31:16]: `dmi_seq_id` (16-bit sequence number echoed to `RDBK_HANDSHAKE_ADDR`)
    //   - Bits [15:8] : `subcmd` (7-bit DMI register address for 0xB1/0xB2, or counter ID for 0xBB)
    //   - Bits [7:0]  : Command opcode (`MBX_CMD_*`)
    //
    // Upon completing a command, `tb_top.sv` writes the 32-bit result to
    // `RDBK_SCRATCHPAD_ADDR` (`RDBK_ARENA_BASE_ADDR + 0x0C00`) and then writes `{16'h0, dmi_seq_id}`
    // to `RDBK_HANDSHAKE_ADDR` (`RDBK_ARENA_BASE_ADDR + 0x0C04`) via `write_dccm_word()`.
    //
    // DMI Register Layout (`design/dbg/el2_dbg.sv` & `docs/source/debugging.md`, #564):
    //   - `0x10` (`dmcontrol`):
    //       * Bit [0] (`dmactive`): 1 = Debug Module active (ungates `dbg_dm_rst_l`).
    //   - `0x48` (`dccm_wr_rdbk_status`):
    //       * Bit [31]            : `valid` (`dccm_wr_rdbk_fault_valid`), sticky first-fault-wins,
    //                               R/W1C (cleared by writing `1` to bit 31).
    //       * Bits [30:DCCM_BITS] : Reserved (hardwired to `0`).
    //       * Bits [DCCM_BITS-1:0]: `address` (`dccm_wr_rdbk_fault_addr`), byte offset of the
    //                               first faulted store since the last W1C clear.
    //   - `0x49` (`dccm_wr_rdbk_data`):
    //       * Bits [31:0]         : `data` (`dccm_wr_rdbk_fault_data[31:0]`), raw 32-bit SRAM
    //                               data word read back during the latched fault.
    //   - `0x4A` (`dccm_wr_rdbk_ecc`):
    //       * Bits [31:7]         : Reserved (hardwired to `0`).
    //       * Bits [6:0]          : `ecc` (`dccm_wr_rdbk_fault_data[38:32]`), raw 7-bit SECDED
    //                               ECC syndrome read back alongside `dccm_wr_rdbk_data`.
    localparam logic [pt.DCCM_BITS-1:0] RDBK_ARENA_OFFSET = 1'b1 << (pt.DCCM_BITS - 1);
    localparam logic [31:0] RDBK_ARENA_BASE_ADDR     = `RV_DCCM_SADR + 32'(RDBK_ARENA_OFFSET);
    localparam logic [31:0] RDBK_SCRATCHPAD_ADDR     = RDBK_ARENA_BASE_ADDR + 32'h0000_0C00;
    localparam logic [31:0] RDBK_HANDSHAKE_ADDR      = RDBK_ARENA_BASE_ADDR + 32'h0000_0C04;
    localparam logic [31:0] RDBK_DMA_WR_COLL_ADDR    = RDBK_ARENA_BASE_ADDR + 32'h0000_0400;
    localparam logic [31:0] RDBK_DMA_RD_SNOOP_ADDR   = RDBK_ARENA_BASE_ADDR + 32'h0000_0410;
    localparam logic [31:0] RDBK_DMA_RD_DEFER_ADDR   = RDBK_ARENA_BASE_ADDR + 32'h0000_0420;
    localparam logic [31:0] RDBK_ECC_SNOOP_ADDR      = RDBK_ARENA_BASE_ADDR + 32'h0000_0430;
    localparam logic [31:0] RDBK_ECC_DEFER_SEED_ADDR = RDBK_ARENA_BASE_ADDR + 32'h0000_0444;
    localparam logic [31:0] RDBK_FUZZ_CPU_BASE_ADDR  = RDBK_ARENA_BASE_ADDR + 32'h0000_0000;
    localparam logic [31:0] RDBK_FUZZ_DMA_BASE_ADDR  = RDBK_ARENA_BASE_ADDR + 32'h0000_0200;

    localparam logic [7:0]  MBX_CMD_ARM_WR_SKIP      = 8'hB0; // Suppress DCCM SRAM WE on next store to test arena
    localparam logic [7:0]  MBX_CMD_DMI_READ         = 8'hB1; // Read DMI register `subcmd[6:0]` (`0x48`-`0x4A`)
    localparam logic [7:0]  MBX_CMD_DMI_WRITE        = 8'hB2; // Write DMI register (`0x10` dmactive=1, `0x48` W1C)
    localparam logic [7:0]  MBX_CMD_GET_PULSES       = 8'hB4; // Read cumulative `dccm_write_readback_error` count
    localparam logic [7:0]  MBX_CMD_ARM_DMA_WR_COLL  = 8'hB5; // WR_SYS_001: Arm top-level DMA write collision
    localparam logic [7:0]  MBX_CMD_ARM_DMA_RD_SNOOP = 8'hB6; // WR_SYS_002A: Arm top-level DMA read snoop collision
    localparam logic [7:0]  MBX_CMD_ARM_DMA_RD_DEFER = 8'hB7; // WR_SYS_002B: Arm top-level DMA read steal deferral
    localparam logic [7:0]  MBX_CMD_ARM_ECC_SNOOP    = 8'hB8; // WR_SYS_003A: Arm 1-bit SRAM bit-flip on store to RDBK_ECC_SNOOP_ADDR
    localparam logic [7:0]  MBX_CMD_SEED_ECC_DEFER   = 8'hB9; // WR_SYS_003B: Seed 1-bit SRAM ECC error at RDBK_ECC_DEFER_SEED_ADDR
    localparam logic [7:0]  MBX_CMD_RDBK_COUNTERS    = 8'hBB; // Reset (`subcmd=0`) or query (`subcmd=1..15`) RTL counters
    localparam logic [7:0]  MBX_CMD_ARM_ADDR_FLIP    = 8'hBC; // WR_FI_003: Arm 1-cycle address bit-0 flip on next store to test arena
    localparam logic [7:0]  MBX_CMD_ARM_WFI_WAKEUP   = 8'hBD; // WR_XFEAT_003: Arm low-power halt/wakeup sequencer (`subcmd=1` mpmc, `subcmd=2` i_cpu_halt_req)
    localparam logic [7:0]  MBX_CMD_FUZZ_DMA_CTRL    = 8'hBE; // WR_FI_005: Start (`subcmd=1`) or stop (`subcmd=0`) autonomous LFSR DMA traffic
    localparam logic [7:0]  MBX_CMD_FUZZ_FAULT_CTRL  = 8'hBF; // Phase B Chaos Monkey: Start (`subcmd=1`) or stop (`subcmd=0`) random write fault injection

    localparam logic [6:0]  DMI_ADDR_DMCONTROL       = 7'h10;
    localparam logic [6:0]  DMI_ADDR_RDBK_STATUS     = 7'h48;
    localparam logic [6:0]  DMI_ADDR_RDBK_DATA       = 7'h49;
    localparam logic [6:0]  DMI_ADDR_RDBK_ECC        = 7'h4A;

    logic        dccm_write_readback_error;
    logic        dccm_wr_skip_armed;
    wire         dccm_wr_skip_active;
    logic        rdbk_addr_flip_armed;
    wire         rdbk_addr_flip_active;
    int          dccm_wr_rdbk_err_pulse_count;
    int          rdbk_arm_count;
    int          rdbk_snoop_lo_count;
    int          rdbk_snoop_hi_count;
    int          rdbk_steal_count;
    int          rdbk_defer_count;
    int          rdbk_stbuf_full_count;
    int          rdbk_dcls_sym_err_match_count;
    int          rdbk_dcls_main_err_mismatch_count;
    int          rdbk_dcls_shadow_err_mismatch_count;
    int          rdbk_dcls_dmi_rdata_mismatch_count;
    logic        rdbk_dcls_asym_mode;
    logic [6:0]  dmi_target_addr;
    logic [15:0] dmi_seq_id;
    typedef enum logic [2:0] {
        DMI_IDLE,
        DMI_RD_CYCLE1,
        DMI_RD_CYCLE2,
        DMI_WR_CYCLE1,
        DMI_WR_CYCLE2
    } dmi_fsm_t;
    dmi_fsm_t dmi_fsm;
    assign dccm_wr_skip_active = dccm_wr_skip_armed && el2_mem_export.dccm_clken && (|el2_mem_export.dccm_wren_bank) &&
                                 (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_addr_lo >= RDBK_ARENA_OFFSET);
    assign rdbk_addr_flip_active = rdbk_addr_flip_armed && el2_mem_export.dccm_clken && (|el2_mem_export.dccm_wren_bank) &&
                                   (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_addr_lo >= RDBK_ARENA_OFFSET);

    // WR_XFEAT_003: Low-power halt/pause and wakeup sequencer state (#572)
    typedef enum logic [2:0] {
        WFI_IDLE,
        WFI_WAIT_HALT,
        WFI_WAIT_RDBK_ARM,
        WFI_WAIT_HALT_ACK,
        WFI_HOLD_HALT,
        WFI_WAIT_RUN_ACK
    } wfi_fsm_t;
    wfi_fsm_t    wfi_fsm;
    logic [2:0]  wfi_delay_cnt;
    logic        tb_wfi_halt_req;
    logic        tb_wfi_run_req;
    logic        halt_or_pause_q;
    int          wfi_halt_observed_cnt;

    // WR_FI_005 & Phase B Chaos Monkey: Autonomous DMA & Fault Injection state (#572)
    logic        fuzz_dma_en;
    logic        fuzz_dma_stop_pending;
    logic [15:0] fuzz_dma_stop_seq_id;
    logic [31:0] fuzz_dma_lfsr;
    logic [3:0]  fuzz_dma_delay_cnt;
    logic [31:0] fuzz_dma_wdata_word;
    logic        rdbk_dma_check_rdata;
    int          fuzz_dma_trxn_cnt;

    logic        fuzz_fault_en;
    logic [31:0] fuzz_fault_lfsr;
    logic        chaos_fault_in_flight;
    logic [2:0]  chaos_cooldown_cnt;
    int          chaos_saved_bank;
    int          chaos_saved_indx;
    logic [38:0] chaos_saved_codeword;
    int          chaos_injected_cnt;
    int          chaos_resolved_err_cnt;
    logic        chaos_first_fault_captured;
    logic [pt.DCCM_BITS-1:0] chaos_first_fault_addr;

    wire [pt.DCCM_BANK_BITS-1:0] chaos_target_bank =
        rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_addr_lo[pt.DCCM_WIDTH_BITS+:pt.DCCM_BANK_BITS];
    wire chaos_inject_active =
        fuzz_fault_en &&
        ~chaos_fault_in_flight &&
        (chaos_cooldown_cnt == 3'd0) &&
        ~rvtop_wrapper.rvtop.veer.lsu.dccm_wr_rdbk_pend_ff &&
        rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_arm &&
        ~rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.ld_single_ecc_error_r &&
        ~rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.ld_single_ecc_error_r_ff &&
        el2_mem_export.dccm_clken &&
        el2_mem_export.dccm_wren_bank[chaos_target_bank] &&
        (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_addr_lo >= RDBK_ARENA_OFFSET) &&
        (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_addr_lo < RDBK_FUZZ_DMA_BASE_ADDR[pt.DCCM_BITS-1:0]) &&
        (fuzz_fault_lfsr[2:0] == 3'h5);
    logic        chaos_wren_skip_active;
    logic [38:0] chaos_fdata_flip_mask;

    // Top-level DMA slave bus & 1-bit SRAM ECC stimulus state for System Integration (#512)
    logic        rdbk_dma_wr_coll_armed;
    logic        rdbk_dma_rd_snoop_armed;
    logic        rdbk_dma_rd_defer_armed;
    logic        rdbk_ecc_snoop_flip_armed;
    wire         rdbk_ecc_snoop_flip_active;
    assign rdbk_ecc_snoop_flip_active = rdbk_ecc_snoop_flip_armed && el2_mem_export.dccm_clken &&
                                        (|el2_mem_export.dccm_wren_bank) &&
                                        (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_addr_lo == RDBK_ECC_SNOOP_ADDR[pt.DCCM_BITS-1:0]);

    typedef enum logic [2:0] {
        RDBK_DMA_IDLE,
        RDBK_DMA_AHB_ADDR_WAIT,
        RDBK_DMA_AHB_DATA,
        RDBK_DMA_AXI_DELAY,
        RDBK_DMA_AXI_REQ,
        RDBK_DMA_AXI_RSP,
        RDBK_DMA_WAIT_DONE
    } rdbk_dma_fsm_t;
    rdbk_dma_fsm_t rdbk_dma_fsm;
    logic [31:0] rdbk_dma_target_addr;
    logic [31:0] rdbk_dma_exp_rdata;
    logic        rdbk_dma_is_write;
    logic        rdbk_dma_axi_awvalid_q;
    logic        rdbk_dma_axi_wvalid_q;
    logic        rdbk_dma_axi_arvalid_q;
    wire         rdbk_dma_stim_armed = rdbk_dma_wr_coll_armed | rdbk_dma_rd_snoop_armed | rdbk_dma_rd_defer_armed;
    wire         rdbk_dma_bus_mux_en = rdbk_dma_stim_armed | fuzz_dma_en | (rdbk_dma_fsm != RDBK_DMA_IDLE);
    wire [31:0]  rdbk_dma_trigger_store_addr = rdbk_dma_wr_coll_armed  ? RDBK_DMA_WR_COLL_ADDR :
                                               (rdbk_dma_rd_snoop_armed ? RDBK_DMA_RD_SNOOP_ADDR : RDBK_DMA_RD_DEFER_ADDR);
    wire         rdbk_dma_trigger_store_in_d = rdbk_dma_stim_armed && (rdbk_dma_fsm == RDBK_DMA_IDLE) &&
                                               rvtop_wrapper.rvtop.veer.lsu.lsu_pkt_d.valid &&
                                               rvtop_wrapper.rvtop.veer.lsu.lsu_pkt_d.store &&
                                               ~rvtop_wrapper.rvtop.veer.lsu.lsu_pkt_d.dma &&
                                               (rvtop_wrapper.rvtop.veer.lsu.lsu_addr_d == rdbk_dma_trigger_store_addr);

    wire         tb_dma_ahb_addr_phase = ((rdbk_dma_fsm == RDBK_DMA_IDLE) && rdbk_dma_trigger_store_in_d) ||
                                         (rdbk_dma_fsm == RDBK_DMA_AHB_ADDR_WAIT);
    wire         tb_dma_ahb_active     = tb_dma_ahb_addr_phase || (rdbk_dma_fsm == RDBK_DMA_AHB_DATA) ||
                                         (rdbk_dma_fsm == RDBK_DMA_WAIT_DONE);
    wire         tb_dma_hsel           = tb_dma_ahb_addr_phase;
    wire [1:0]   tb_dma_htrans         = tb_dma_ahb_addr_phase ? 2'b10 : 2'b00;
    wire         tb_dma_hwrite         = rdbk_dma_is_write;
    wire [31:0]  tb_dma_haddr          = rdbk_dma_target_addr;
    wire [63:0]  tb_dma_hwdata         = fuzz_dma_en ? {2{fuzz_dma_wdata_word}} : 64'hAABBCCDD_AABBCCDD;

    wire         tb_dma_axi_active     = (rdbk_dma_fsm != RDBK_DMA_IDLE);
    wire         tb_dma_axi_awvalid    = rdbk_dma_axi_awvalid_q;
    wire         tb_dma_axi_wvalid     = rdbk_dma_axi_wvalid_q;
    wire         tb_dma_axi_arvalid    = rdbk_dma_axi_arvalid_q;
    wire [31:0]  tb_dma_addr           = rdbk_dma_target_addr;
    wire [63:0]  tb_dma_wdata          = fuzz_dma_en ? {2{fuzz_dma_wdata_word}} : 64'hAABBCCDD_AABBCCDD;
    wire [7:0]   tb_dma_wstrb          = rdbk_dma_target_addr[2] ? 8'hF0 : 8'h0F;
`endif

    // Reconstruct 32-bit MUBI vectors transmitted via 32-bit tohost mailbox writes.
    // Since tohost is a 32-bit register and command opcodes occupy the lower byte (bits [7:0]),
    // a 32-bit MUBI payload shifted by 8 bits loses its top 8 bits (e.g. 0x55555555 becomes 0x00555555).
    // For 32-bit MUBI configurations, this function reconstructs the full 32-bit vector from the lower 24 payload bits.
    function automatic el2_mubi_pkg::el2_mubi_t decode_mubi_mailbox(input logic [55:0] raw_payload);
        logic [31:0] mubi_true_32, mubi_false_32;
        mubi_true_32  = 32'(el2_mubi_pkg::El2MuBiTrue);
        mubi_false_32 = 32'(el2_mubi_pkg::El2MuBiFalse);
        if (el2_mubi_pkg::El2MuBiWidth == 32) begin
            if (raw_payload[23:0] == mubi_true_32[23:0]) begin
                return el2_mubi_pkg::El2MuBiTrue;
            end else if (raw_payload[23:0] == mubi_false_32[23:0]) begin
                return el2_mubi_pkg::El2MuBiFalse;
            end else if (raw_payload[23:0] == (mubi_true_32[23:0] ^ 24'd1)) begin
                return (el2_mubi_pkg::El2MuBiTrue ^ 32'd1);
            end else if (raw_payload[23:0] == (mubi_false_32[23:0] ^ 24'd1)) begin
                return (el2_mubi_pkg::El2MuBiFalse ^ 32'd1);
            end else begin
                return el2_mubi_pkg::el2_mubi_t'(raw_payload);
            end
        end else begin
            return el2_mubi_pkg::el2_mubi_t'(raw_payload);
        end
    endfunction

    always @(negedge core_clk or negedge rst_l) begin
        if (rst_l == 0) begin
            error_injection_mode <= '0;
            x_sanitizer_en <= 1'b0;
            iccm_dma_32b_rd_mode <= 2'b00;
            next_dbus_error <= '0;
            next_ibus_error <= '0;
            inject_veer_in_dist <= '0;

            inject_lockstep_in_dist <= '0;
            clear_inject_in_dist <= '0;
            rst_l_cmd <= '1;
            porst_l_cmd <= '1;
            at_newline <= 1'b1;
            inject_veer_in_dist_no <= '0;
            inject_lockstep_in_dist_no <= '0;
        `ifdef RV_LOCKSTEP_ENABLE
            disable_corruption_detection_i <= el2_mubi_pkg::El2MuBiFalse;
            lockstep_err_injection_en_i <= el2_mubi_pkg::El2MuBiFalse;
        `endif // RV_LOCKSTEP_ENABLE
        end else begin
            nmi_assert_int <= nmi_assert_int >> 1;
            soft_int <= 0;
            timer_int <= 0;
            extintsrc_req[1] <= 0;
            clear_inject_in_dist <= '0;
            cycleCnt <= cycleCnt+1;
            rst_l_cmd <= {rst_l_cmd[6:0], rst_l_cmd[0]};
            porst_l_cmd <= {porst_l_cmd[6:0], porst_l_cmd[0]};
            // timeout monitor
            if(cycleCnt == MAX_CYCLES) begin
                $display ("Hit max cycle count (%0d) .. stopping", cycleCnt);
                $display("TEST_FAILED");
                `ifdef TB_SILENT_FAIL
                    $finish;
                `else
                    $fatal;
                `endif // TB_SILENT_FAIL
            end
            // console Monitor
            if( mailbox_data_val & mailbox_write) begin
                if (at_newline) begin
                    $fwrite(fd,"[%0t ns] %c", $time, mailbox_data[7:0]);
                    $write("[%0t ns] %c", $time, mailbox_data[7:0]);
                end else begin
                    $fwrite(fd,"%c", mailbox_data[7:0]);
                    $write("%c", mailbox_data[7:0]);
                end
                at_newline <= (mailbox_data[7:0] == 8'ha);
            end
            // Interrupt signals control
            // data[7:0] == 0x80 - clear ext irq line index given by data[15:8]
            // data[7:0] == 0x81 - set ext irq line index given by data[15:8]
            // data[7:0] == 0x82 - clean NMI, timer and soft irq lines to bits data[8:10]
            // data[7:0] == 0x83 - set NMI, timer and soft irq lines to bits data[8:10]
            // data[7:0] == 0x86 - Trigger external interrupt
            // data[7:0] == 0x87 - (AXI4) Trigger data bus error on the next load/store
            // data[7:0] == 0x88 - (AXI4) Trigger instruction bus error on the next load/store
            // data[7:0] == 0x8c - Halt the core through the PMU interface and resume it after 100 cycles
            // data[7:0] == 0x90 - clear all interrupt request signals
            if(mailbox_write && (mailbox_data[7:0] >= 8'h80 && mailbox_data[7:0] < 8'h87)) begin
                if (mailbox_data[7:0] == 8'h80) begin
                    if (mailbox_data[15:8] > 0 && mailbox_data[15:8] < pt.PIC_TOTAL_INT && nmi_assert_int == 4'b0000)
                        extintsrc_req[mailbox_data[15:8]] <= 1'b0;
                    nmi_assert_int <= 4'b1111;
                end
                if (mailbox_data[7:0] == 8'h81) begin
                    if (mailbox_data[15:8] > 0 && mailbox_data[15:8] < pt.PIC_TOTAL_INT)
                        extintsrc_req[mailbox_data[15:8]] <= 1'b1;
                    nmi_vector[31:1] <= {mailbox_data[31:8], 7'h00};
                end
                if (mailbox_data[7:0] == 8'h82 && nmi_assert_int == 4'b0000) begin
                    nmi_assert_int   <= {4{nmi_int & ~mailbox_data[8]}};
                    timer_int <= timer_int & ~mailbox_data[9];
                    soft_int  <= soft_int  & ~mailbox_data[10];
                end
                if (mailbox_data[7:0] == 8'h83 && nmi_assert_int == 4'b0000) begin
                    nmi_assert_int   <= {4{nmi_int |  mailbox_data[8]}};
                    timer_int <= timer_int |  mailbox_data[9];
                    soft_int  <= soft_int  |  mailbox_data[10];
                end
                if (mailbox_data[7:0] == 8'h84) begin
                    soft_int <= 1;
                end
                if (mailbox_data[7:0] == 8'h85) begin
                    timer_int <= 1;
                end
                if (mailbox_data[7:0] == 8'h86) begin
                    extintsrc_req[1] <= 1;
                end
            end
            if(mailbox_write && (mailbox_data[7:0] == 8'h8c) && (mailbox_data[15:8] == 8'h00)) begin
                force i_cpu_halt_req = 1'b1;
                wait (o_cpu_halt_ack == 1'b1);
                @(posedge core_clk);
                release i_cpu_halt_req;
                i_cpu_halt_req = 1'b0;  // a released variable keeps its forced value
                repeat (100) @(posedge core_clk);
                force i_cpu_run_req = 1'b1;
                wait (o_cpu_run_ack == 1'b1);
                @(posedge core_clk);
                release i_cpu_run_req;
                i_cpu_run_req = 1'b0;   // a released variable keeps its forced value
            end
            if(mailbox_write && (mailbox_data[7:0] == 8'h90)) begin
                extintsrc_req  <= {pt.PIC_TOTAL_INT-1{1'b0}};
                nmi_assert_int <= 4'b0000;
                timer_int      <= 1'b0;
                soft_int       <= 1'b0;
            end
        `ifdef RV_LOCKSTEP_ENABLE
            extintsrc_req[2] <= corruption_detected_o != el2_mubi_pkg::El2MuBiFalse;
            // data[7:0] == 0x91 - Inject error to VeeR core input
            // Overridden signal ID is passed through mailbox_data[16:8]
            if (mailbox_write && (mailbox_data[7:0] == 8'h91)) begin
                inject_veer_in_dist <= 1'b1;
                inject_veer_in_dist_no <= mailbox_data[16:8];
            end
            // data[7:0] == 0x92 - Inject error to Lockstep VeeR core input
            if (mailbox_write && (mailbox_data[7:0] == 8'h92)) begin
                inject_lockstep_in_dist <= 1'b1;
                inject_lockstep_in_dist_no <= mailbox_data[16:8];
            end

            if (mailbox_write && (mailbox_data[7:0] == 8'h93)) begin
                lockstep_err_injection_en_i <= decode_mubi_mailbox(mailbox_data[63:8]);
            end
            if (mailbox_write && (mailbox_data[7:0] == 8'h94)) begin
                disable_corruption_detection_i <= decode_mubi_mailbox(mailbox_data[63:8]);
            end
            if (mailbox_write && (mailbox_data[7:0] == 8'h95)) begin
                clear_inject_in_dist <= 1'b1;
                inject_veer_in_dist <= 1'b0;
                inject_lockstep_in_dist <= 1'b0;
            end
        `endif // RV_LOCKSTEP_ENABLE
            if(mailbox_write && (mailbox_data[7:0] == 8'h96)) begin
                $display("[%0t ns] Reset all",$time);
                rst_l_cmd <= 8'b1;
            end
            if (mailbox_write && (mailbox_data[7:0] == 8'h97)) begin
                $display("[%0t ns] Reset all (including debug module)", $time);
                rst_l_cmd   <= 8'h01;
                porst_l_cmd <= 8'h01;
            end
            // CPU debug enter/exit sequence
            if(mailbox_write && (mailbox_data[7:0] == 8'hA0)) begin
                $display("Request to halt CPU");
                mpc_debug_halt_req = 1'b1;

                $display("Wait for CPU to ACK halt request");
                @(posedge mpc_debug_halt_ack);
                mpc_debug_halt_req = 1'b0;

                $display("CPU ACKed halt request, request to run CPU");
                mpc_debug_run_req = 1'b1;

                $display("Wait for CPU to ACK run request");
                @(posedge mpc_debug_run_ack);
                mpc_debug_run_req = 1'b0;
                $display("CPU ACKed run request");
            end
            // ECC error injection
            if(mailbox_write && (mailbox_data[7:0] == 8'he0)) begin
                $display("[%0t ns] Injecting single bit ICCM error",$time);
                error_injection_mode.iccm_single_bit_error <= 1'b1;
            end
            else if(mailbox_write && (mailbox_data[7:0] == 8'he1)) begin
                $display("[%0t ns] Injecting double bit ICCM error",$time);
                error_injection_mode.iccm_double_bit_error <= 1'b1;
            end
            else if(mailbox_write && (mailbox_data[7:0] == 8'he2)) begin
                $display("[%0t ns] Injecting single bit DCCM error",$time);
                error_injection_mode.dccm_single_bit_error <= 1'b1;
            end
            else if(mailbox_write && (mailbox_data[7:0] == 8'he3)) begin
                $display("[%0t ns] Injecting double bit DCCM error",$time);
                error_injection_mode.dccm_double_bit_error <= 1'b1;
            end
            else if(mailbox_write && (mailbox_data[7:0] == 8'he4)) begin
                $display("[%0t ns] Disable ECC error injection",$time);
                error_injection_mode <= '0;
            end
            // ICCM XOR fault injection (PR #481 / PR #489)
            else if(mailbox_write && (mailbox_data[7:0] == 8'he5)) begin
                $display("[%0t ns] Injecting ICCM Address Fault", $time);
                error_injection_mode.iccm_addr_fault <= 1'b1;
                x_sanitizer_en <= 1'b1;
            end
            else if(mailbox_write && (mailbox_data[7:0] == 8'he6)) begin
                $display("[%0t ns] Injecting ICCM Write Enable Fault", $time);
                error_injection_mode.iccm_wren_fault <= 1'b1;
                x_sanitizer_en <= 1'b1;
            end
            else if(mailbox_write && (mailbox_data[7:0] == 8'he7)) begin
                $display("[%0t ns] Injecting ICCM Access (ME/clken) Fault", $time);
                error_injection_mode.iccm_access_fault <= 1'b1;
                x_sanitizer_en <= 1'b1;
            end
            else if(mailbox_write && (mailbox_data[7:0] == 8'he8)) begin
                $display("[%0t ns] Disable ICCM Fault Injection", $time);
                error_injection_mode.iccm_addr_fault <= 1'b0;
                error_injection_mode.iccm_wren_fault <= 1'b0;
                error_injection_mode.iccm_access_fault <= 1'b0;
            end
            // DCCM XOR fault injection (PR #492)
            else if(mailbox_write && (mailbox_data[7:0] == 8'he9)) begin
                $display("[%0t ns] Injecting DCCM Address Fault", $time);
                error_injection_mode.dccm_addr_fault <= 1'b1;
                x_sanitizer_en <= 1'b1;
            end
            else if(mailbox_write && (mailbox_data[7:0] == 8'hea)) begin
                $display("[%0t ns] Injecting DCCM Write Enable Fault", $time);
                error_injection_mode.dccm_wren_fault <= 1'b1;
                x_sanitizer_en <= 1'b1;
            end
            else if(mailbox_write && (mailbox_data[7:0] == 8'heb)) begin
                $display("[%0t ns] Injecting DCCM Access (ME/clken) Fault", $time);
                error_injection_mode.dccm_access_fault <= 1'b1;
                x_sanitizer_en <= 1'b1;
            end
            else if(mailbox_write && (mailbox_data[7:0] == 8'hec)) begin
                $display("[%0t ns] Disable DCCM Fault Injection", $time);
                error_injection_mode.dccm_addr_fault <= 1'b0;
                error_injection_mode.dccm_wren_fault <= 1'b0;
                error_injection_mode.dccm_access_fault <= 1'b0;
            end
            // ICCM 32-bit word DMA slave read stimulus helpers (Issue #550 / PR #552)
            else if(mailbox_write && (mailbox_data[7:0] == 8'hed)) begin
                iccm_dma_32b_rd_mode <= 2'b01; // Force 32-bit even-word (`addr[2]=0, sz=3'b010`) on ICCM DMA reads
            end
            else if(mailbox_write && (mailbox_data[7:0] == 8'hee)) begin
                iccm_dma_32b_rd_mode <= 2'b10; // Force 32-bit odd-word (`addr[2]=1, sz=3'b010`) on ICCM DMA reads
            end
            else if(mailbox_write && (mailbox_data[7:0] == 8'hef)) begin
                iccm_dma_32b_rd_mode <= 2'b00; // Restore default 64-bit (`sz=3'b011`) ICCM DMA reads
            end
            // Memory signature dump
            if(mailbox_write && (mailbox_data[7:0] == 8'hFF || mailbox_data[7:0] == 8'hFE || mailbox_data[7:0] == 8'h01)) begin
                if (mem_signature_begin < mem_signature_end) begin
                    dump_signature();
                end
            end
            // End Of test monitor
            if (mailbox_write && (mailbox_data[7:0] == 8'hFE)) begin
                `ifdef RV_LOCKSTEP_ENABLE
                // Corruption injection should cause the `corruption_detected_o` to be asserted
                // The reason why it's determined here is that it's on the system integrating VeeR
                // to determine exact behavior and status report of this indicator
                    if (corruption_detected_o != el2_mubi_pkg::El2MuBiTrue) begin
                        $display("[%0t ns] No core corruption detected..\n",$time);
                        $display("[%0t ns] TEST_FAILED",$time);
                        `ifdef TB_SILENT_FAIL
                            $finish;
                        `else
                            $fatal;
                        `endif // TB_SILENT_FAIL
                    end else begin
                        $display("[%0t ns] Core corruption has been detected..\n",$time);
                        $display("[%0t ns] TEST_PASSED",$time);
                        $finish;
                    end
                `else
                    $display("[%0t ns] DCLS feature is disabled. No corruption will be detected.\n",$time);
                    $display("[%0t ns] TEST_PASSED",$time);
                    $finish;
                `endif // RV_LOCKSTEP_ENABLE
            end
            if(mailbox_write && mailbox_data[7:0] == 8'hff) begin
                $display("[%0t ns] TEST_PASSED",$time);
                `ifndef GATELEVEL_DUT
                    $display("[%0t ns] \nFinished : minstret = %0d, mcycle = %0d",$time, `DEC.tlu.minstretl[31:0],`DEC.tlu.mcyclel[31:0]);
                `endif
                $display("[%0t ns] See \"exec.log\" for execution trace with register updates..\n",$time);
                // OpenOCD test breaks if simulation closes the TCP connection first.
                // This delay allows OpenOCD to close the connection before the #finish.
            `ifndef GATELEVEL_DUT
                #15000;
            `endif
                $finish;
            end
            else if(mailbox_write && mailbox_data[7:0] == 8'h1) begin
                $display("[%0t ns] TEST_FAILED",$time);
                `ifdef TB_SILENT_FAIL
                    $finish;
                `else
                    $fatal;
                `endif // TB_SILENT_FAIL
            end
        end
    end

    `ifdef RV_BUILD_AXI4
    // this needs to be a separate block due to sensitivity to other signals
    always @(negedge core_clk or lsu_axi_bvalid or lsu_axi_rvalid or ifu_axi_rvalid or ifu_axi_rid) begin
        if (mailbox_write && mailbox_data[7:0] == 8'h87)
            // wait for current transaction that to complete to not trigger error on it
            @(negedge lsu_axi_bvalid) next_dbus_error <= 1;
        if (mailbox_write && mailbox_data[7:0] == 8'h88)
            @(negedge ifu_axi_rvalid or ifu_axi_rid) next_ibus_error <= 1;
        // turn off forcing dbus error after a transaction
        if (next_dbus_error)
            @(negedge lsu_axi_bvalid or negedge lsu_axi_rvalid) next_dbus_error <= 0;
        if (next_ibus_error)
            @(negedge ifu_axi_rvalid or ifu_axi_rid) next_ibus_error <= 0;
    end

    logic [1:0] lsu_axi_rresp_override;
    logic [1:0] lsu_axi_bresp_override;
    logic [1:0] ifu_axi_rresp_override;
    always_comb begin
        lsu_axi_rresp_override = lsu_axi_rresp;
        lsu_axi_bresp_override = lsu_axi_bresp;
        ifu_axi_rresp_override = ifu_axi_rresp;
        if (next_dbus_error) begin
            // force slave bus error
            if (lsu_axi_rvalid)
                lsu_axi_rresp_override = 2'b10;
            if (lsu_axi_bvalid)
                lsu_axi_bresp_override = 2'b10;
        end
        if (next_ibus_error) begin
            if (ifu_axi_rvalid)
                ifu_axi_rresp_override = 2'b10;
        end
    end
    `endif

`ifdef RV_LOCKSTEP_ENABLE
`define LOCKSTEP rvtop_wrapper.rvtop.lockstep
`define LOCKSTEP_CORE rvtop_wrapper.rvtop.lockstep.xshadow_core
`define LOCKSTEP_CONST_DELAY_ASSERT_DISABLE rvtop_wrapper.rvtop.disable_const_delay_assertion
`ifdef RV_ASSERT_ON
  `define RV_ASSERT_OR_VERILATOR
`elsif VERILATOR
  `define RV_ASSERT_OR_VERILATOR
`endif
`endif

`ifdef TB_ICACHE_FAULT_INJ
    tb_icache_fault_inj #(.pt(pt)) u_icache_fault_inj (
        .core_clk       (core_clk),
        .rst_l_combined (rst_l_combined),
        .mailbox_write  (mailbox_write),
        .mailbox_data   (mailbox_data)
    );
`else
    logic       ic_perr_r_d1;
    logic [3:0] ic_addr_err_cnt;
    logic       next_ic_addr_error_d1;

`ifdef RV_LOCKSTEP_ENABLE
    // Delay pipeline to synchronize shadow core (LOCKSTEP_CORE) internal IFU fault
    // injection and release with the configured lockstep delay (pt.LOCKSTEP_DELAY).
    localparam int unsigned LockstepDelay = 32'(pt.LOCKSTEP_DELAY);
    logic [4:0] shadow_ic_addr_error_q;
    logic       shadow_ic_addr_error;
    logic       shadow_ic_addr_error_d1;

    always @(posedge core_clk or negedge rst_l_combined) begin
        if (~rst_l_combined) begin
            shadow_ic_addr_error_q  <= '0;
            shadow_ic_addr_error_d1 <= 1'b0;
        end else begin
            shadow_ic_addr_error_q  <= {shadow_ic_addr_error_q[3:0], next_ic_addr_error};
            shadow_ic_addr_error_d1 <= shadow_ic_addr_error;
        end
    end

    assign shadow_ic_addr_error = (LockstepDelay == 0) ? next_ic_addr_error :
                                                         shadow_ic_addr_error_q[LockstepDelay - 1];
`endif

    // =========================================================================
    // ICache Fault Injection & micect CSR (0x7F0) Hardware Counter Timing:
    // 1. Mailbox writes (0x89: data fault, 0x8A: address infection, 0x8B: hit fault)
    //    force corruption on the ICache read path and temporarily disable lockstep
    //    constant delay assertions (`LOCKSTEP_CONST_DELAY_ASSERT_DISABLE).
    //    - Signal Hierarchies:
    //      - Mailboxes 0x89 & 0x8B force `rvtop_wrapper.rvtop.ic_rd_data`: This is the
    //        142-bit top-level read data bus in el2_veer_wrapper connecting el2_mem to
    //        both main core (el2_veer) and lockstep (el2_veer_lockstep). Forcing this
    //        shared bus feeds both cores naturally (with lockstep delay), so no separate
    //        LOCKSTEP_CORE force is needed.
    //      - Mailbox 0x8A forces `ifu.mem_ctl.ifu_fetch_addr_int_f` (bit ICACHE_TAG_INDEX_LO
    //        flipped via XOR): This is an internal signal inside each core's IFU (not present
    //        at wrapper level). Hence, both primary core and `LOCKSTEP_CORE are forced
    //        explicitly, with `LOCKSTEP_CORE delayed by `pt.LOCKSTEP_DELAY` cycles.
    // 2. On the subsequent ICache access, the core detects an ECC/parity error and
    //    pulses `rvtop.veer.dec.tlu.ic_perr_r` for 1 cycle.
    // 3. In el2_dec_tlu_ctl.sv, `ic_perr_r` synchronously increments the `micect` CSR:
    //      assign micect_inc[26:0] = micect[26:0] + {26'b0, ic_perr_r};
    // 4. Hardware invalidates the line, flushes the pipeline, and restarts the fetch
    //    from the SoC bus (AXI4/AHB).
    // 5. tb_top samples `ic_perr_r` as `ic_perr_r_d1` (1-cycle delay) to release the
    //    forced signals and re-enable assertions, allowing the core's bus refetch to
    //    complete cleanly. By the time software resumes and reads `micect`, the
    //    hardware counter increment has already taken place.
    // =========================================================================
`ifndef GATELEVEL_DUT
    always @(posedge core_clk or negedge rst_l_combined) begin
        if (~rst_l_combined) begin
            next_ic_error         <= 0;
            next_ic_addr_error    <= 0;
            next_ic_addr_error_d1 <= 0;
            next_ic_hit_error     <= 0;
            next_ic_tag_error     <= 0;
            ic_perr_r_d1          <= 0;
            ic_addr_err_cnt       <= '0;
            release rvtop_wrapper.rvtop.ic_tag_perr;
            `ifdef RV_ASSERT_OR_VERILATOR
                release `LOCKSTEP_CONST_DELAY_ASSERT_DISABLE;
            `endif
        end else begin
            ic_perr_r_d1          <= `VEER.dec.tlu.ic_perr_r;
            next_ic_addr_error_d1 <= next_ic_addr_error;

            // Mailbox 0x89: Force ICache read data corruption (forces data bit 0 of both banks of
            // ic_rd_data). ic_rd_data is in physical bank order, so the fetched (lower address)
            // chunk can come from either half; corrupting both makes the injection address-independent.
            if (mailbox_write && mailbox_data[7:0] == 8'h89) begin
                `ifdef RV_ASSERT_OR_VERILATOR
                    force `LOCKSTEP_CONST_DELAY_ASSERT_DISABLE = '1;
                `endif
                next_ic_error <= 1;
                force rvtop_wrapper.rvtop.ic_rd_data = `RV_ICACHE_ECC ? {71'h1, 71'h1}
                                                                      : {6'b0, 68'h1, 68'h1};
            end else if (next_ic_error && ic_perr_r_d1) begin
                next_ic_error <= 0;
                release rvtop_wrapper.rvtop.ic_rd_data;
                `ifdef RV_ASSERT_OR_VERILATOR
                    release `LOCKSTEP_CONST_DELAY_ASSERT_DISABLE;
                `endif
            end

            // Mailbox 0x8A: Force address XOR mismatch (1-bit flip on ifu_fetch_addr_int_f).
            // Injected unconditionally: triggers ECC/parity error when RV_ICACHE_ADDR_XOR=1,
            // and slips undetected (released after 8 ICache hits) when RV_ICACHE_ADDR_XOR=0.
            if (mailbox_write && mailbox_data[7:0] == 8'h8A) begin
                `ifdef RV_ASSERT_OR_VERILATOR
                    force `LOCKSTEP_CONST_DELAY_ASSERT_DISABLE = '1;
                `endif
                next_ic_addr_error <= 1;
                ic_addr_err_cnt    <= '0;
            end else if (next_ic_addr_error) begin
                if (ic_perr_r_d1 || (ic_addr_err_cnt == 4'd8)) begin
                    next_ic_addr_error <= 0;
                    ic_addr_err_cnt    <= '0;
                end else if (`VEER.ifu.mem_ctl.ic_act_hit_f) begin
                    ic_addr_err_cnt <= ic_addr_err_cnt + 4'd1;
                end
            end

            // Re-enable lockstep constant-delay assertion once the shadow core (which trails
            // the main core by LockstepDelay cycles, including LockstepDelay=0) releases its force.
            `ifdef RV_ASSERT_OR_VERILATOR
            if (!shadow_ic_addr_error && shadow_ic_addr_error_d1) begin
                release `LOCKSTEP_CONST_DELAY_ASSERT_DISABLE;
            end
            `endif

            // Mailbox 0x8B: Force multi-bit read data corruption (hit logic / way selection fault).
            // Targets shared wrapper bus rvtop_wrapper.rvtop.ic_rd_data (same as 0x89) to corrupt
            // way-muxed data arriving at both primary and lockstep cores.
            if (mailbox_write && mailbox_data[7:0] == 8'h8B) begin
                `ifdef RV_ASSERT_OR_VERILATOR
                    force `LOCKSTEP_CONST_DELAY_ASSERT_DISABLE = '1;
                `endif
                next_ic_hit_error <= 1;
                // Corrupt read data to simulate incorrect way selection / hit logic fault.
                // Uses 16'h5557 pattern (odd parity per 16-bit chunk) so both Parity and ECC detectors trigger.
                // Applied to both banks, as ic_rd_data is in physical bank order (see 0x89).
                force rvtop_wrapper.rvtop.ic_rd_data = `RV_ICACHE_ECC ? {71'h5557_5557_5557_5557, 71'h5557_5557_5557_5557}
                                                                      : {6'b0, 68'h5557_5557_5557_5557, 68'h5557_5557_5557_5557};
            end else if (next_ic_hit_error && ic_perr_r_d1) begin
                next_ic_hit_error <= 0;
                release rvtop_wrapper.rvtop.ic_rd_data;
                `ifdef RV_ASSERT_OR_VERILATOR
                    release `LOCKSTEP_CONST_DELAY_ASSERT_DISABLE;
                `endif
            end

            // Mailbox 0x8D: Force single-bit ICache tag parity/ECC error on shared wrapper signal
            // rvtop_wrapper.rvtop.ic_tag_perr (feeding both primary and lockstep cores).
            if (mailbox_write && mailbox_data[7:0] == 8'h8D) begin
                `ifdef RV_ASSERT_OR_VERILATOR
                    force `LOCKSTEP_CONST_DELAY_ASSERT_DISABLE = '1;
                `endif
                next_ic_tag_error <= 1;
                force rvtop_wrapper.rvtop.ic_tag_perr = 1'b1;
            end else if (next_ic_tag_error && ic_perr_r_d1) begin
                next_ic_tag_error <= 0;
                release rvtop_wrapper.rvtop.ic_tag_perr;
                `ifdef RV_ASSERT_OR_VERILATOR
                    release `LOCKSTEP_CONST_DELAY_ASSERT_DISABLE;
                `endif
            end
        end
    end

    // =========================================================================
    // Mailbox 0x8A Dynamic Address Bit-Flip Force & Release:
    // Because `ifu_fetch_addr_int_f` updates on every fetch cycle from the F-stage
    // register (`ifu_fetch_addr_f_ff`), a combinational block is used so the forced
    // value tracks the current cycle's fetch address with bit `ICACHE_TAG_INDEX_LO`
    // inverted (`^ 1`).
    // - When `next_ic_addr_error` / `shadow_ic_addr_error` are 0 (all normal cycles),
    //   all branches evaluate to false and no force or release is executed.
    // - When the error flag transitions from 1 -> 0 (`_d1` pulse), a single-shot
    //   `release` restores normal operation.
    // =========================================================================
    always @(*) begin
        if (next_ic_addr_error) begin
            force `VEER.ifu.mem_ctl.ifu_fetch_addr_int_f =
                `VEER.ifu.mem_ctl.ifu_fetch_addr_f_ff.dout ^
                31'(1 << (pt.ICACHE_TAG_INDEX_LO - 1));
        end else if (next_ic_addr_error_d1) begin
            release `VEER.ifu.mem_ctl.ifu_fetch_addr_int_f;
        end

`ifdef RV_LOCKSTEP_ENABLE
        if (shadow_ic_addr_error) begin
            force `LOCKSTEP_CORE.ifu.mem_ctl.ifu_fetch_addr_int_f =
                `LOCKSTEP_CORE.ifu.mem_ctl.ifu_fetch_addr_f_ff.dout ^
                31'(1 << (pt.ICACHE_TAG_INDEX_LO - 1));
        end else if (shadow_ic_addr_error_d1) begin
            release `LOCKSTEP_CORE.ifu.mem_ctl.ifu_fetch_addr_int_f;
        end
`endif
    end
`endif
`endif // !TB_ICACHE_FAULT_INJ

`ifdef RV_DCCM_WR_READBACK
    always @(posedge core_clk or negedge rst_l_combined) begin
        if (~rst_l_combined) begin
            dccm_wr_skip_armed                  <= 1'b0;
            rdbk_addr_flip_armed                <= 1'b0;
            dccm_wr_rdbk_err_pulse_count        <= 0;
            rdbk_arm_count                      <= 0;
            rdbk_snoop_lo_count                 <= 0;
            rdbk_snoop_hi_count                 <= 0;
            rdbk_steal_count                    <= 0;
            rdbk_defer_count                    <= 0;
            rdbk_stbuf_full_count               <= 0;
            rdbk_dcls_sym_err_match_count       <= 0;
            rdbk_dcls_main_err_mismatch_count   <= 0;
            rdbk_dcls_shadow_err_mismatch_count <= 0;
            rdbk_dcls_dmi_rdata_mismatch_count  <= 0;
            rdbk_dcls_asym_mode                 <= 1'b0;
            dmi_target_addr                     <= 7'h0;
            dmi_seq_id                          <= 16'h0;
            dmi_fsm                             <= DMI_IDLE;
            wfi_fsm                             <= WFI_IDLE;
            wfi_delay_cnt                       <= 3'd0;
            tb_wfi_halt_req                     <= 1'b0;
            tb_wfi_run_req                      <= 1'b0;
            halt_or_pause_q                     <= 1'b0;
            wfi_halt_observed_cnt               <= 0;
            fuzz_dma_en                         <= 1'b0;
            fuzz_dma_stop_pending               <= 1'b0;
            fuzz_dma_stop_seq_id                <= 16'h0;
            fuzz_dma_lfsr                       <= 32'hACE1_2468;
            fuzz_dma_delay_cnt                  <= 4'd0;
            fuzz_dma_wdata_word                 <= 32'h0;
            rdbk_dma_check_rdata                <= 1'b0;
            fuzz_dma_trxn_cnt                   <= 0;
            fuzz_fault_en                       <= 1'b0;
            fuzz_fault_lfsr                     <= 32'hCAFE_BEEF;
            chaos_fault_in_flight               <= 1'b0;
            chaos_cooldown_cnt                  <= 3'd0;
            chaos_saved_bank                    <= 0;
            chaos_saved_indx                    <= 0;
            chaos_saved_codeword                <= '0;
            chaos_injected_cnt                  <= 0;
            chaos_resolved_err_cnt              <= 0;
            chaos_first_fault_captured          <= 1'b0;
            chaos_first_fault_addr              <= '0;
            rdbk_dma_wr_coll_armed              <= 1'b0;
            rdbk_dma_rd_snoop_armed             <= 1'b0;
            rdbk_dma_rd_defer_armed             <= 1'b0;
            rdbk_ecc_snoop_flip_armed           <= 1'b0;
            rdbk_dma_fsm                        <= RDBK_DMA_IDLE;
            rdbk_dma_target_addr                <= 32'h0;
            rdbk_dma_exp_rdata                  <= 32'h0;
            rdbk_dma_is_write                   <= 1'b0;
            rdbk_dma_axi_awvalid_q              <= 1'b0;
            rdbk_dma_axi_wvalid_q               <= 1'b0;
            rdbk_dma_axi_arvalid_q              <= 1'b0;
        end else begin
            // Track dccm_write_readback_error pulse
            if (dccm_write_readback_error) begin
                dccm_wr_rdbk_err_pulse_count <= dccm_wr_rdbk_err_pulse_count + 1;
                $display("[%0t ns] [TB] dccm_write_readback_error pulse #%0d observed", $time, dccm_wr_rdbk_err_pulse_count + 1);
            end

`ifdef RV_LOCKSTEP_ENABLE
            if (mailbox_write && (mailbox_data[7:0] == 8'h91 || mailbox_data[7:0] == 8'h92)) begin
                rdbk_dcls_asym_mode <= 1'b1;
            end
            // Track DCLS delayed-comparator equivalence & directional mismatch events (#512)
            if (rvtop_wrapper.rvtop.lockstep.delayed_main_core_outputs.dccm_write_readback_error &&
                rvtop_wrapper.rvtop.lockstep.shadow_core_outputs.dccm_write_readback_error &&
                (corruption_detected_o == el2_mubi_pkg::El2MuBiFalse)) begin
                rdbk_dcls_sym_err_match_count <= rdbk_dcls_sym_err_match_count + 1;
            end
            if (rvtop_wrapper.rvtop.lockstep.delayed_main_core_outputs.dccm_write_readback_error &&
                ~rvtop_wrapper.rvtop.lockstep.shadow_core_outputs.dccm_write_readback_error &&
                (corruption_detected_o != el2_mubi_pkg::El2MuBiFalse)) begin
                rdbk_dcls_main_err_mismatch_count <= rdbk_dcls_main_err_mismatch_count + 1;
            end
            if (~rvtop_wrapper.rvtop.lockstep.delayed_main_core_outputs.dccm_write_readback_error &&
                rvtop_wrapper.rvtop.lockstep.shadow_core_outputs.dccm_write_readback_error &&
                (corruption_detected_o != el2_mubi_pkg::El2MuBiFalse)) begin
                rdbk_dcls_shadow_err_mismatch_count <= rdbk_dcls_shadow_err_mismatch_count + 1;
            end
            if ((rvtop_wrapper.rvtop.lockstep.delayed_main_core_outputs.dmi_reg_rdata !=
                 rvtop_wrapper.rvtop.lockstep.shadow_core_outputs.dmi_reg_rdata) &&
                (corruption_detected_o != el2_mubi_pkg::El2MuBiFalse)) begin
                rdbk_dcls_dmi_rdata_mismatch_count <= rdbk_dcls_dmi_rdata_mismatch_count + 1;
            end
`endif

            // Track internal LSU write-readback RTL events in the test arena (offset >= RDBK_ARENA_OFFSET)
            if (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_arm &&
                (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.stbuf_addr_any >= RDBK_ARENA_OFFSET)) begin
                rdbk_arm_count <= rdbk_arm_count + 1;
            end
            if (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_snoop_lo &&
                (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_addr_ff >= RDBK_ARENA_OFFSET)) begin
                rdbk_snoop_lo_count <= rdbk_snoop_lo_count + 1;
            end
            if (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_snoop_hi &&
                (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_addr_ff >= RDBK_ARENA_OFFSET)) begin
                rdbk_snoop_hi_count <= rdbk_snoop_hi_count + 1;
            end
            if (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_issue &&
                (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_addr_ff >= RDBK_ARENA_OFFSET)) begin
                rdbk_steal_count <= rdbk_steal_count + 1;
            end
            if (rvtop_wrapper.rvtop.veer.lsu.dccm_wr_rdbk_pend_ff &&
                ~rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_resolve &&
                (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_addr_ff >= RDBK_ARENA_OFFSET)) begin
                rdbk_defer_count <= rdbk_defer_count + 1;
            end
            if (rvtop_wrapper.rvtop.veer.lsu.stbuf.lsu_stbuf_full_any) begin
                rdbk_stbuf_full_count <= rdbk_stbuf_full_count + 1;
            end

            // Track clock-gated halt_state / pause_state entries for WR_XFEAT_003
            halt_or_pause_q <= (rvtop_wrapper.rvtop.veer.halt_state | rvtop_wrapper.rvtop.veer.pause_state);
            if ((rvtop_wrapper.rvtop.veer.halt_state | rvtop_wrapper.rvtop.veer.pause_state) & ~halt_or_pause_q) begin
                wfi_halt_observed_cnt <= wfi_halt_observed_cnt + 1;
            end

            // Disarm write skip once it fired
            if (dccm_wr_skip_active) begin
                dccm_wr_skip_armed <= 1'b0;
                $display("[%0t ns] [TB] DCCM write-skip injected: suppressed DCCM RAM WE", $time);
            end

            // Disarm WR_FI_003 address-bit-0 flip once it fired
            if (rdbk_addr_flip_active) begin
                rdbk_addr_flip_armed <= 1'b0;
                $display("[%0t ns] [TB] DCCM address-bit-0 flip injected on store to offset 0x%04x",
                         $time, rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_addr_lo);
            end

            // Disarm Phase 4 1-bit SRAM ECC flip once it fired on the store commit
            if (rdbk_ecc_snoop_flip_active) begin
                rdbk_ecc_snoop_flip_armed <= 1'b0;
                $display("[%0t ns] [TB-Phase4] Injected 1-bit SRAM corruption on store to 0x%08x", $time, RDBK_ECC_SNOOP_ADDR);
            end

            // Phase B Chaos Monkey Fault Injector & Hardware Scoreboard (#572)
            if (fuzz_fault_en) begin
                fuzz_fault_lfsr <= {fuzz_fault_lfsr[30:0], 1'b0} ^ (fuzz_fault_lfsr[31] ? 32'h8020_0003 : 32'h0);
            end
            if (chaos_inject_active) begin
                chaos_fault_in_flight <= 1'b1;
                chaos_injected_cnt    <= chaos_injected_cnt + 1;
                chaos_saved_bank      <= int'(chaos_target_bank);
                chaos_saved_indx      <= int'(el2_mem_export.dccm_addr_bank[chaos_target_bank]);
                chaos_saved_codeword  <= {el2_mem_export.dccm_wr_ecc_bank[chaos_target_bank],
                                          el2_mem_export.dccm_wr_data_bank[chaos_target_bank]};
                if (~chaos_first_fault_captured) begin
                    chaos_first_fault_captured <= 1'b1;
                    chaos_first_fault_addr     <= rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_addr_lo;
                end
            end else if (chaos_fault_in_flight && rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_active) begin
                chaos_fault_in_flight <= 1'b0;
                chaos_cooldown_cnt    <= 3'd3;
                if (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_readback_error) begin
                    chaos_resolved_err_cnt <= chaos_resolved_err_cnt + 1;
                end
                // Restore the clean 39-bit codeword after the M-stage readback check has evaluated
                // so subsequent loads/DMA reads do not hit latent uncorrectable ECC errors.
                write_dccm_ram_bank_indx(chaos_saved_bank, chaos_saved_indx, chaos_saved_codeword);
            end else if (~chaos_fault_in_flight && (chaos_cooldown_cnt != 3'd0)) begin
                chaos_cooldown_cnt <= chaos_cooldown_cnt - 3'd1;
            end

            // WR_XFEAT_003 Low-Power Halt & Wakeup Sequencer (#572)
            case (wfi_fsm)
                WFI_IDLE: begin
                    tb_wfi_halt_req <= 1'b0;
                    tb_wfi_run_req  <= 1'b0;
                end
                WFI_WAIT_HALT: begin
                    if (rvtop_wrapper.rvtop.veer.halt_state) begin
                        wfi_delay_cnt <= 3'd4;
                        wfi_fsm       <= WFI_HOLD_HALT;
                    end
                end
                WFI_WAIT_RDBK_ARM: begin
                    if (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_arm &&
                        (rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.stbuf_addr_any >= RDBK_ARENA_OFFSET)) begin
                        tb_wfi_halt_req <= 1'b1;
                        wfi_fsm         <= WFI_WAIT_HALT_ACK;
                    end
                end
                WFI_WAIT_HALT_ACK: begin
                    if (rvtop_wrapper.rvtop.veer.o_cpu_halt_ack && rvtop_wrapper.rvtop.veer.halt_state) begin
                        tb_wfi_halt_req <= 1'b0;
                        wfi_delay_cnt   <= 3'd4;
                        wfi_fsm         <= WFI_HOLD_HALT;
                    end
                end
                WFI_HOLD_HALT: begin
                    if (wfi_delay_cnt == 3'd0) begin
                        tb_wfi_run_req <= 1'b1;
                        wfi_fsm        <= WFI_WAIT_RUN_ACK;
                    end else begin
                        wfi_delay_cnt <= wfi_delay_cnt - 3'd1;
                    end
                end
                WFI_WAIT_RUN_ACK: begin
                    if (rvtop_wrapper.rvtop.veer.o_cpu_run_ack) begin
                        tb_wfi_run_req <= 1'b0;
                        wfi_fsm        <= WFI_IDLE;
                    end
                end
                default: wfi_fsm <= WFI_IDLE;
            endcase

            // Synchronous FSM for DMI and Mailbox operations
            case (dmi_fsm)
                DMI_IDLE: begin
                    if (mailbox_write) begin
                        case (mailbox_data[7:0])
                            MBX_CMD_ARM_WR_SKIP: begin
                                dccm_wr_skip_armed <= 1'b1;
                                dmi_seq_id <= mailbox_data[31:16];
                                write_dccm_word(RDBK_HANDSHAKE_ADDR, {16'h0, mailbox_data[31:16]});
                                $display("[%0t ns] [TB] Mailbox 0xB0: DCCM write-skip armed (seq=%0d)", $time, mailbox_data[31:16]);
                            end
                            // Drive the pre-`dmi_mux` DMI bus (`rvtop.dmi_*`, the output of `dmi_wrapper` /
                            // `dmi_jtag_to_core_sync`) so transactions traverse `dmi_mux` and `el2_dbg` end-to-end
                            // across `0x10` (`dmcontrol`) and `0x48`-`0x4A` (`dccm_wr_rdbk_status/data/ecc`, #564).
                            MBX_CMD_DMI_READ: begin
                                dmi_target_addr <= mailbox_data[14:8];
                                dmi_seq_id      <= mailbox_data[31:16];
                                dmi_fsm         <= DMI_RD_CYCLE1;
                            end
                            MBX_CMD_DMI_WRITE: begin
                                dmi_target_addr <= mailbox_data[14:8];
                                dmi_seq_id      <= mailbox_data[31:16];
                                dmi_fsm         <= DMI_WR_CYCLE1;
                            end
                            MBX_CMD_GET_PULSES: begin
                                dmi_seq_id <= mailbox_data[31:16];
                                write_dccm_word(RDBK_SCRATCHPAD_ADDR, dccm_wr_rdbk_err_pulse_count);
                                write_dccm_word(RDBK_HANDSHAKE_ADDR, {16'h0, mailbox_data[31:16]});
                                $display("[%0t ns] [TB] Mailbox 0xB4: reported pulse count = %0d (seq=%0d)", $time, dccm_wr_rdbk_err_pulse_count, mailbox_data[31:16]);
                            end
                            MBX_CMD_ARM_DMA_WR_COLL: begin
                                rdbk_dma_wr_coll_armed  <= 1'b1;
                                rdbk_dma_fsm            <= RDBK_DMA_IDLE;
                                rdbk_dma_target_addr    <= RDBK_DMA_WR_COLL_ADDR;
                                rdbk_dma_exp_rdata      <= 32'h0;
                                rdbk_dma_is_write       <= 1'b1;
                                rdbk_dma_check_rdata    <= 1'b0;
                                rdbk_dma_axi_awvalid_q  <= 1'b0;
                                rdbk_dma_axi_wvalid_q   <= 1'b0;
                                rdbk_dma_axi_arvalid_q  <= 1'b0;
                                dmi_seq_id              <= mailbox_data[31:16];
                                write_dccm_word(RDBK_SCRATCHPAD_ADDR, 32'h1);
                                write_dccm_word(RDBK_HANDSHAKE_ADDR, {16'h0, mailbox_data[31:16]});
                                $display("[%0t ns] [TB] Mailbox 0xB5: Phase 1 (Real DMA Write Collision) armed (seq=%0d)", $time, mailbox_data[31:16]);
                            end
                            MBX_CMD_ARM_DMA_RD_SNOOP: begin
                                rdbk_dma_rd_snoop_armed <= 1'b1;
                                rdbk_dma_fsm            <= RDBK_DMA_IDLE;
                                rdbk_dma_target_addr    <= RDBK_DMA_RD_SNOOP_ADDR;
                                rdbk_dma_exp_rdata      <= 32'h7777_8888;
                                rdbk_dma_is_write       <= 1'b0;
                                rdbk_dma_check_rdata    <= 1'b1;
                                rdbk_dma_axi_awvalid_q  <= 1'b0;
                                rdbk_dma_axi_wvalid_q   <= 1'b0;
                                rdbk_dma_axi_arvalid_q  <= 1'b0;
                                dmi_seq_id              <= mailbox_data[31:16];
                                write_dccm_word(RDBK_SCRATCHPAD_ADDR, 32'h1);
                                write_dccm_word(RDBK_HANDSHAKE_ADDR, {16'h0, mailbox_data[31:16]});
                                $display("[%0t ns] [TB] Mailbox 0xB6: Phase 2 (Real DMA Read Snoop) armed (seq=%0d)", $time, mailbox_data[31:16]);
                            end
                            MBX_CMD_ARM_DMA_RD_DEFER: begin
                                rdbk_dma_rd_defer_armed <= 1'b1;
                                rdbk_dma_fsm            <= RDBK_DMA_IDLE;
                                rdbk_dma_target_addr    <= RDBK_DMA_WR_COLL_ADDR;
                                rdbk_dma_exp_rdata      <= 32'hAABB_CCDD;
                                rdbk_dma_is_write       <= 1'b0;
                                rdbk_dma_check_rdata    <= 1'b1;
                                rdbk_dma_axi_awvalid_q  <= 1'b0;
                                rdbk_dma_axi_wvalid_q   <= 1'b0;
                                rdbk_dma_axi_arvalid_q  <= 1'b0;
                                dmi_seq_id              <= mailbox_data[31:16];
                                write_dccm_word(RDBK_SCRATCHPAD_ADDR, 32'h1);
                                write_dccm_word(RDBK_HANDSHAKE_ADDR, {16'h0, mailbox_data[31:16]});
                                $display("[%0t ns] [TB] Mailbox 0xB7: Phase 3 (Real DMA Read Steal Deferral) armed (seq=%0d)", $time, mailbox_data[31:16]);
                            end
                            MBX_CMD_ARM_ECC_SNOOP: begin
                                rdbk_ecc_snoop_flip_armed <= 1'b1;
                                dmi_seq_id                <= mailbox_data[31:16];
                                write_dccm_word(RDBK_SCRATCHPAD_ADDR, 32'h1);
                                write_dccm_word(RDBK_HANDSHAKE_ADDR, {16'h0, mailbox_data[31:16]});
                                $display("[%0t ns] [TB] Mailbox 0xB8: Phase 4 (Real ECC 1-Bit Snoop) armed (seq=%0d)", $time, mailbox_data[31:16]);
                            end
                            MBX_CMD_SEED_ECC_DEFER: begin
                                dmi_seq_id <= mailbox_data[31:16];
                                write_dccm_word_single_ecc_err(RDBK_ECC_DEFER_SEED_ADDR, 32'h1234_5678);
                                write_dccm_word(RDBK_SCRATCHPAD_ADDR, 32'h1);
                                write_dccm_word(RDBK_HANDSHAKE_ADDR, {16'h0, mailbox_data[31:16]});
                                $display("[%0t ns] [TB] Mailbox 0xB9: Phase 5 (Real ECC 1-Bit Steal Deferral) corrupted 0x%08x (seq=%0d)",
                                         $time, RDBK_ECC_DEFER_SEED_ADDR, mailbox_data[31:16]);
                            end
                            MBX_CMD_ARM_ADDR_FLIP: begin
                                rdbk_addr_flip_armed <= 1'b1;
                                dmi_seq_id           <= mailbox_data[31:16];
                                write_dccm_word(RDBK_SCRATCHPAD_ADDR, 32'h1);
                                write_dccm_word(RDBK_HANDSHAKE_ADDR, {16'h0, mailbox_data[31:16]});
                                $display("[%0t ns] [TB] Mailbox 0xBC: WR_FI_003 address-bit-0 flip armed (seq=%0d)",
                                         $time, mailbox_data[31:16]);
                            end
                            MBX_CMD_ARM_WFI_WAKEUP: begin
                                dmi_seq_id      <= mailbox_data[31:16];
                                tb_wfi_halt_req <= 1'b0;
                                tb_wfi_run_req  <= 1'b0;
                                if (mailbox_data[15:8] == 8'd1) begin
                                    wfi_fsm <= WFI_WAIT_HALT;
                                end else if (mailbox_data[15:8] == 8'd2) begin
                                    wfi_fsm <= WFI_WAIT_RDBK_ARM;
                                end else begin
                                    wfi_fsm <= WFI_IDLE;
                                end
                                write_dccm_word(RDBK_SCRATCHPAD_ADDR, 32'h1);
                                write_dccm_word(RDBK_HANDSHAKE_ADDR, {16'h0, mailbox_data[31:16]});
                                $display("[%0t ns] [TB] Mailbox 0xBD: WR_XFEAT_003 WFI wakeup armed (mode=%0d, seq=%0d)",
                                         $time, mailbox_data[15:8], mailbox_data[31:16]);
                            end
                            MBX_CMD_FUZZ_DMA_CTRL: begin
                                dmi_seq_id <= mailbox_data[31:16];
                                if (mailbox_data[15:8] != 8'd0) begin
                                    fuzz_dma_en           <= 1'b1;
                                    fuzz_dma_stop_pending <= 1'b0;
                                    fuzz_dma_lfsr         <= 32'hACE1_2468 ^ {16'h0, mailbox_data[31:16]};
                                    fuzz_dma_delay_cnt    <= 4'd3;
                                    rdbk_dma_check_rdata  <= 1'b0;
                                    write_dccm_word(RDBK_SCRATCHPAD_ADDR, 32'h1);
                                    write_dccm_word(RDBK_HANDSHAKE_ADDR, {16'h0, mailbox_data[31:16]});
                                    $display("[%0t ns] [TB] Mailbox 0xBE: Autonomous LFSR DMA traffic ENABLED (seq=%0d)",
                                             $time, mailbox_data[31:16]);
                                end else begin
                                    fuzz_dma_en <= 1'b0;
                                    if ((rdbk_dma_fsm == RDBK_DMA_IDLE) && ~rvtop_wrapper.rvtop.veer.dma_ctrl.dma_active) begin
                                        fuzz_dma_stop_pending <= 1'b0;
                                        write_dccm_word(RDBK_SCRATCHPAD_ADDR, fuzz_dma_trxn_cnt);
                                        write_dccm_word(RDBK_HANDSHAKE_ADDR, {16'h0, mailbox_data[31:16]});
                                        $display("[%0t ns] [TB] Mailbox 0xBE: Autonomous LFSR DMA traffic DISABLED (%0d trxns, seq=%0d)",
                                                 $time, fuzz_dma_trxn_cnt, mailbox_data[31:16]);
                                    end else begin
                                        fuzz_dma_stop_pending <= 1'b1;
                                        fuzz_dma_stop_seq_id  <= mailbox_data[31:16];
                                    end
                                end
                            end
                            MBX_CMD_FUZZ_FAULT_CTRL: begin
                                dmi_seq_id <= mailbox_data[31:16];
                                if (mailbox_data[15:8] != 8'd0) begin
                                    fuzz_fault_en   <= 1'b1;
                                    fuzz_fault_lfsr <= 32'hCAFE_BEEF ^ {16'h0, mailbox_data[31:16]};
                                end else begin
                                    fuzz_fault_en   <= 1'b0;
                                end
                                write_dccm_word(RDBK_SCRATCHPAD_ADDR, chaos_injected_cnt);
                                write_dccm_word(RDBK_HANDSHAKE_ADDR, {16'h0, mailbox_data[31:16]});
                                $display("[%0t ns] [TB] Mailbox 0xBF: Chaos Monkey fault injector mode=%0d (injected=%0d, resolved=%0d, seq=%0d)",
                                         $time, mailbox_data[15:8], chaos_injected_cnt, chaos_resolved_err_cnt, mailbox_data[31:16]);
                            end
                            MBX_CMD_RDBK_COUNTERS: begin
                                dmi_seq_id <= mailbox_data[31:16];
                                case (mailbox_data[15:8])
                                    8'd0: begin
                                        rdbk_arm_count                      <= 0;
                                        rdbk_snoop_lo_count                 <= 0;
                                        rdbk_snoop_hi_count                 <= 0;
                                        rdbk_steal_count                    <= 0;
                                        rdbk_defer_count                    <= 0;
                                        rdbk_stbuf_full_count               <= 0;
                                        rdbk_dcls_sym_err_match_count       <= 0;
                                        rdbk_dcls_main_err_mismatch_count   <= 0;
                                        rdbk_dcls_shadow_err_mismatch_count <= 0;
                                        rdbk_dcls_dmi_rdata_mismatch_count  <= 0;
                                        rdbk_dcls_asym_mode                 <= 1'b0;
                                        chaos_injected_cnt                  <= 0;
                                        chaos_resolved_err_cnt              <= 0;
                                        chaos_first_fault_captured          <= 1'b0;
                                        chaos_first_fault_addr              <= '0;
                                        fuzz_dma_trxn_cnt                   <= 0;
                                        wfi_halt_observed_cnt               <= 0;
                                        write_dccm_word(RDBK_SCRATCHPAD_ADDR, 32'h0);
                                    end
                                    8'd1:  write_dccm_word(RDBK_SCRATCHPAD_ADDR, rdbk_arm_count);
                                    8'd2:  write_dccm_word(RDBK_SCRATCHPAD_ADDR, rdbk_snoop_lo_count);
                                    8'd3:  write_dccm_word(RDBK_SCRATCHPAD_ADDR, rdbk_snoop_hi_count);
                                    8'd4:  write_dccm_word(RDBK_SCRATCHPAD_ADDR, rdbk_steal_count);
                                    8'd5:  write_dccm_word(RDBK_SCRATCHPAD_ADDR, rdbk_defer_count);
                                    8'd6:  write_dccm_word(RDBK_SCRATCHPAD_ADDR, rdbk_stbuf_full_count);
                                    8'd7:  write_dccm_word(RDBK_SCRATCHPAD_ADDR, rdbk_dcls_sym_err_match_count);
                                    8'd8:  write_dccm_word(RDBK_SCRATCHPAD_ADDR, rdbk_dcls_main_err_mismatch_count);
                                    8'd9:  write_dccm_word(RDBK_SCRATCHPAD_ADDR, rdbk_dcls_shadow_err_mismatch_count);
                                    8'd10: write_dccm_word(RDBK_SCRATCHPAD_ADDR, rdbk_dcls_dmi_rdata_mismatch_count);
                                    8'd11: write_dccm_word(RDBK_SCRATCHPAD_ADDR, chaos_injected_cnt);
                                    8'd12: write_dccm_word(RDBK_SCRATCHPAD_ADDR, chaos_resolved_err_cnt);
                                    8'd13: write_dccm_word(RDBK_SCRATCHPAD_ADDR, 32'(chaos_first_fault_addr));
                                    8'd14: write_dccm_word(RDBK_SCRATCHPAD_ADDR, fuzz_dma_trxn_cnt);
                                    8'd15: write_dccm_word(RDBK_SCRATCHPAD_ADDR, wfi_halt_observed_cnt);
                                    default: write_dccm_word(RDBK_SCRATCHPAD_ADDR, 32'h0);
                                endcase
                                write_dccm_word(RDBK_HANDSHAKE_ADDR, {16'h0, mailbox_data[31:16]});
                            end
                            default: ;
                        endcase
                    end
                end

                DMI_RD_CYCLE1: begin
                    // Hold `dmi_en` asserted across this clock edge so `el2_dbg.dmi_rddata_reg`
                    // captures `dmi_reg_rdata_din` into `dmi_rdata`.
                    dmi_fsm <= DMI_RD_CYCLE2;
                end

                DMI_RD_CYCLE2: begin
                    write_dccm_word(RDBK_SCRATCHPAD_ADDR, rvtop_wrapper.rvtop.dmi_rdata);
                    write_dccm_word(RDBK_HANDSHAKE_ADDR, {16'h0, dmi_seq_id});
                    $display("[%0t ns] [TB] DMI read reg 0x%0h returned 0x%08x (seq=%0d)", $time, dmi_target_addr, rvtop_wrapper.rvtop.dmi_rdata, dmi_seq_id);
                    dmi_fsm <= DMI_IDLE;
                end

                DMI_WR_CYCLE1: begin
                    // Hold `dmi_en` and `dmi_wr_en` asserted across this clock edge so `el2_dbg`
                    // commits the write (e.g. `dmactive=1` on `0x10` or W1C clear on `0x48[31]`).
                    dmi_fsm <= DMI_WR_CYCLE2;
                end

                DMI_WR_CYCLE2: begin
                    if (dmi_target_addr == DMI_ADDR_RDBK_STATUS) begin
                        chaos_first_fault_captured <= 1'b0;
                        chaos_first_fault_addr     <= '0;
                    end
                    write_dccm_word(RDBK_SCRATCHPAD_ADDR, 32'h0);
                    write_dccm_word(RDBK_HANDSHAKE_ADDR, {16'h0, dmi_seq_id});
                    $display("[%0t ns] [TB] DMI write reg 0x%0h completed (seq=%0d)", $time, dmi_target_addr, dmi_seq_id);
                    dmi_fsm <= DMI_IDLE;
                end

                default: dmi_fsm <= DMI_IDLE;
            endcase

            // Top-Level DMA Slave Bus Stimulus Sequencer (WR_SYS_001..002B & WR_FI_005 Autonomous Fuzzing)
            if (rdbk_dma_bus_mux_en || fuzz_dma_stop_pending) begin
                case (rdbk_dma_fsm)
                    RDBK_DMA_IDLE: begin
                        if (rdbk_dma_stim_armed && rdbk_dma_trigger_store_in_d) begin
`ifdef RV_BUILD_AHB_LITE
                            if (dma_hready_out) begin
                                rdbk_dma_fsm <= RDBK_DMA_AHB_DATA;
                            end else begin
                                rdbk_dma_fsm <= RDBK_DMA_AHB_ADDR_WAIT;
                            end
`elsif RV_BUILD_AXI4
                            rdbk_dma_fsm <= RDBK_DMA_AXI_DELAY;
`endif
                        end else if (fuzz_dma_stop_pending && ~rvtop_wrapper.rvtop.veer.dma_ctrl.dma_active) begin
                            fuzz_dma_stop_pending <= 1'b0;
                            write_dccm_word(RDBK_SCRATCHPAD_ADDR, fuzz_dma_trxn_cnt);
                            write_dccm_word(RDBK_HANDSHAKE_ADDR, {16'h0, fuzz_dma_stop_seq_id});
                            $display("[%0t ns] [TB] Mailbox 0xBE: Autonomous LFSR DMA traffic DISABLED (%0d trxns, seq=%0d)",
                                     $time, fuzz_dma_trxn_cnt, fuzz_dma_stop_seq_id);
                        end else if (fuzz_dma_en && ~fuzz_dma_stop_pending) begin
                            fuzz_dma_lfsr <= {fuzz_dma_lfsr[30:0], 1'b0} ^ (fuzz_dma_lfsr[31] ? 32'h8020_0003 : 32'h0);
                            if (fuzz_dma_delay_cnt == 4'd0) begin
                                if (fuzz_dma_lfsr[0] == 1'b0) begin
                                    // 50%: DMA Read from Active CPU Scratch Region (RDBK_FUZZ_CPU_BASE_ADDR + 0x000..0x1FC)
                                    rdbk_dma_target_addr <= RDBK_FUZZ_CPU_BASE_ADDR + {23'h0, fuzz_dma_lfsr[7:1], 2'b00};
                                    rdbk_dma_is_write    <= 1'b0;
                                end else begin
                                    // 50%: DMA R/W to Dedicated Autonomous DMA Region (RDBK_FUZZ_DMA_BASE_ADDR + 0x000..0x1FC)
                                    rdbk_dma_target_addr <= RDBK_FUZZ_DMA_BASE_ADDR + {23'h0, fuzz_dma_lfsr[7:1], 2'b00};
                                    rdbk_dma_is_write    <= fuzz_dma_lfsr[8];
                                end
                                fuzz_dma_wdata_word  <= fuzz_dma_lfsr ^ 32'h5A5A_C3C3;
                                rdbk_dma_check_rdata <= 1'b0;
                                fuzz_dma_delay_cnt   <= fuzz_dma_lfsr[12:9];
                                fuzz_dma_trxn_cnt    <= fuzz_dma_trxn_cnt + 1;
`ifdef RV_BUILD_AHB_LITE
                                rdbk_dma_fsm         <= RDBK_DMA_AHB_ADDR_WAIT;
`elsif RV_BUILD_AXI4
                                rdbk_dma_fsm         <= RDBK_DMA_AXI_DELAY;
`endif
                            end else begin
                                fuzz_dma_delay_cnt <= fuzz_dma_delay_cnt - 4'd1;
                            end
                        end
                    end

`ifdef RV_BUILD_AHB_LITE
                    RDBK_DMA_AHB_ADDR_WAIT: begin
                        if (dma_hready_out) begin
                            rdbk_dma_fsm <= RDBK_DMA_AHB_DATA;
                        end
                    end

                    RDBK_DMA_AHB_DATA: begin
                        if (dma_hready_out) begin
                            if ((dma_hresp != 1'b0) && ~fuzz_fault_en) begin
                                $fatal(1, "[TB-DMA-AHB] Unexpected AHB error response (hresp=%0b) on addr 0x%08x",
                                       dma_hresp, rdbk_dma_target_addr);
                            end
                            if (~rdbk_dma_is_write && rdbk_dma_check_rdata &&
                                ((rdbk_dma_target_addr[2] ? dma_hrdata[63:32] : dma_hrdata[31:0]) != rdbk_dma_exp_rdata)) begin
                                $fatal(1, "[TB-DMA-AHB] Read data mismatch on addr 0x%08x: expected 0x%08x, got 0x%08x",
                                       rdbk_dma_target_addr, rdbk_dma_exp_rdata,
                                       (rdbk_dma_target_addr[2] ? dma_hrdata[63:32] : dma_hrdata[31:0]));
                            end
                            rdbk_dma_fsm <= RDBK_DMA_WAIT_DONE;
                        end
                    end
`endif

`ifdef RV_BUILD_AXI4
                    RDBK_DMA_AXI_DELAY: begin
                        rdbk_dma_axi_awvalid_q <= rdbk_dma_is_write;
                        rdbk_dma_axi_wvalid_q  <= rdbk_dma_is_write;
                        rdbk_dma_axi_arvalid_q <= ~rdbk_dma_is_write;
                        rdbk_dma_fsm           <= RDBK_DMA_AXI_REQ;
                    end

                    RDBK_DMA_AXI_REQ: begin
                        if (rdbk_dma_axi_awvalid_q && dma_axi_awready) begin
                            rdbk_dma_axi_awvalid_q <= 1'b0;
                        end
                        if (rdbk_dma_axi_wvalid_q && dma_axi_wready) begin
                            rdbk_dma_axi_wvalid_q <= 1'b0;
                        end
                        if (rdbk_dma_axi_arvalid_q && dma_axi_arready) begin
                            rdbk_dma_axi_arvalid_q <= 1'b0;
                        end
                        if ((rdbk_dma_is_write &&
                             (~rdbk_dma_axi_awvalid_q || dma_axi_awready) &&
                             (~rdbk_dma_axi_wvalid_q  || dma_axi_wready)) ||
                            (~rdbk_dma_is_write &&
                             (~rdbk_dma_axi_arvalid_q || dma_axi_arready))) begin
                            rdbk_dma_fsm <= RDBK_DMA_AXI_RSP;
                        end
                    end

                    RDBK_DMA_AXI_RSP: begin
                        if (rdbk_dma_is_write && dma_axi_bvalid) begin
                            if (dma_axi_bresp != 2'b00) begin
                                $fatal(1, "[TB-DMA-AXI] Unexpected AXI write error response (bresp=%0b) on addr 0x%08x",
                                       dma_axi_bresp, rdbk_dma_target_addr);
                            end
                            rdbk_dma_fsm <= RDBK_DMA_WAIT_DONE;
                        end else if (~rdbk_dma_is_write && dma_axi_rvalid) begin
                            if ((dma_axi_rresp != 2'b00) && ~fuzz_fault_en) begin
                                $fatal(1, "[TB-DMA-AXI] Unexpected AXI read error response (rresp=%0b) on addr 0x%08x",
                                       dma_axi_rresp, rdbk_dma_target_addr);
                            end
                            if (rdbk_dma_check_rdata &&
                                ((rdbk_dma_target_addr[2] ? dma_axi_rdata[63:32] : dma_axi_rdata[31:0]) != rdbk_dma_exp_rdata)) begin
                                $fatal(1, "[TB-DMA-AXI] Read data mismatch on addr 0x%08x: expected 0x%08x, got 0x%08x",
                                       rdbk_dma_target_addr, rdbk_dma_exp_rdata,
                                       (rdbk_dma_target_addr[2] ? dma_axi_rdata[63:32] : dma_axi_rdata[31:0]));
                            end
                            rdbk_dma_fsm <= RDBK_DMA_WAIT_DONE;
                        end
                    end
`endif

                    RDBK_DMA_WAIT_DONE: begin
                        if (~rvtop_wrapper.rvtop.veer.dma_ctrl.dma_active) begin
                            rdbk_dma_wr_coll_armed  <= 1'b0;
                            rdbk_dma_rd_snoop_armed <= 1'b0;
                            rdbk_dma_rd_defer_armed <= 1'b0;
                            rdbk_dma_fsm            <= RDBK_DMA_IDLE;
                        end
                    end

                    default: rdbk_dma_fsm <= RDBK_DMA_IDLE;
                endcase
            end
        end
    end

    // Drive and release the pre-`dmi_mux` DMI signals (`rvtop.dmi_*`) on `negedge core_clk`
    // while `core_clk == 0` so negative-level clock-gating latches (`TEC_RV_ICG`) in `el2_dbg`
    // and `posedge core_clk` input delay registers in `el2_veer_lockstep` observe identical
    // single-cycle setup/hold timing without active-region races.
    always @(negedge core_clk or negedge rst_l_combined) begin
        if (~rst_l_combined) begin
            release rvtop_wrapper.rvtop.dmi_en;
            release rvtop_wrapper.rvtop.dmi_wr_en;
            release rvtop_wrapper.rvtop.dmi_addr;
            release rvtop_wrapper.rvtop.dmi_wdata;
        end else begin
            case (dmi_fsm)
                DMI_RD_CYCLE1: begin
                    force rvtop_wrapper.rvtop.dmi_en    = 1'b1;
                    force rvtop_wrapper.rvtop.dmi_wr_en = 1'b0;
                    force rvtop_wrapper.rvtop.dmi_addr  = dmi_target_addr;
                    force rvtop_wrapper.rvtop.dmi_wdata = 32'h0;
                end
                DMI_WR_CYCLE1: begin
                    force rvtop_wrapper.rvtop.dmi_en    = 1'b1;
                    force rvtop_wrapper.rvtop.dmi_wr_en = 1'b1;
                    force rvtop_wrapper.rvtop.dmi_addr  = dmi_target_addr;
                    force rvtop_wrapper.rvtop.dmi_wdata = (dmi_target_addr == DMI_ADDR_DMCONTROL) ?
                                                          32'h0000_0001 : 32'h8000_0000;
                end
                default: begin
                    release rvtop_wrapper.rvtop.dmi_en;
                    release rvtop_wrapper.rvtop.dmi_wr_en;
                    release rvtop_wrapper.rvtop.dmi_addr;
                    release rvtop_wrapper.rvtop.dmi_wdata;
                end
            endcase
        end
    end

`ifdef RV_ASSERT_OR_VERILATOR
    // WR_SYS_001: Whenever a write-readback window is pending and a DMA write is requested,
    // `dccm_ready` and `dma_dccm_req` must be held low until the readback check resolves.
    property p_dccm_wr_rdbk_dma_wr_stall;
        @(posedge core_clk) disable iff (~rst_l_combined)
        (rvtop_wrapper.rvtop.veer.lsu.dccm_wr_rdbk_pend_ff &&
         rvtop_wrapper.rvtop.veer.dma_mem_write)
        |-> (~rvtop_wrapper.rvtop.veer.lsu.dccm_ready &&
             ~rvtop_wrapper.rvtop.veer.dma_dccm_req);
    endproperty
    assert_dccm_wr_rdbk_dma_wr_stall: assert property (p_dccm_wr_rdbk_dma_wr_stall)
        else $fatal(1, "[SVA] WR_SYS_001: DMA write was not stalled while dccm_wr_rdbk_pend_ff=1");

    // WR_SYS_002A & WR_SYS_003A: Whenever a D-stage DCCM read (CPU load or DMA read) targets
    // the pending readback word address, the check must resolve via snoop without stealing the port.
    property p_dccm_wr_rdbk_snoop_no_steal;
        @(posedge core_clk) disable iff (~rst_l_combined)
        (rvtop_wrapper.rvtop.veer.lsu.dccm_wr_rdbk_pend_ff &&
         rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.lsu_dccm_rden_d &&
         ((rvtop_wrapper.rvtop.veer.lsu.lsu_addr_d[pt.DCCM_BITS-1:0] == rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_addr_ff) ||
          (rvtop_wrapper.rvtop.veer.lsu.end_addr_d[pt.DCCM_BITS-1:0] == rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_addr_ff)))
        |-> ((rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_snoop_lo ||
              rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_snoop_hi) &&
             ~rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_issue &&
             rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_resolve);
    endproperty
    assert_dccm_wr_rdbk_snoop_no_steal: assert property (p_dccm_wr_rdbk_snoop_no_steal)
        else $fatal(1, "[SVA] WR_SYS_002A/003A: Matching D-stage read did not resolve readback via snoop");

    // WR_SYS_002B: Whenever a D-stage DCCM read (CPU load or DMA read) targets a different address,
    // the read must take priority (`~dccm_wr_rdbk_issue && ~dccm_wr_rdbk_resolve`) and defer the steal.
    property p_dccm_wr_rdbk_read_defer;
        @(posedge core_clk) disable iff (~rst_l_combined)
        (rvtop_wrapper.rvtop.veer.lsu.dccm_wr_rdbk_pend_ff &&
         rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.lsu_dccm_rden_d &&
         ~rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_snoop_lo &&
         ~rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_snoop_hi)
        |-> (~rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_issue &&
             ~rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_resolve);
    endproperty
    assert_dccm_wr_rdbk_read_defer: assert property (p_dccm_wr_rdbk_read_defer)
        else $fatal(1, "[SVA] WR_SYS_002B: Non-matching D-stage read did not defer readback steal");

    // WR_SYS_003B: Whenever a single-bit ECC correction write-back (`ld_single_ecc_error_r_ff`) occurs
    // while `dccm_wr_rdbk_pend_ff` is high and no snoop covers the address, the steal must be deferred.
    property p_dccm_wr_rdbk_ecc_scrub_defer;
        @(posedge core_clk) disable iff (~rst_l_combined)
        (rvtop_wrapper.rvtop.veer.lsu.dccm_wr_rdbk_pend_ff &&
         rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.ld_single_ecc_error_r_ff &&
         ~rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_snoop_lo &&
         ~rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_snoop_hi)
        |-> (~rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_issue &&
             ~rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_resolve);
    endproperty
    assert_dccm_wr_rdbk_ecc_scrub_defer: assert property (p_dccm_wr_rdbk_ecc_scrub_defer)
        else $fatal(1, "[SVA] WR_SYS_003B: Single-bit ECC correction scrub did not defer readback steal");

    // Pending window retention: whenever `dccm_wr_rdbk_pend_ff` is deferred (`~dccm_wr_rdbk_resolve`),
    // `dccm_wr_rdbk_pend_ff` must remain asserted on the next clock cycle.
    property p_dccm_wr_rdbk_pend_retained_on_defer;
        @(posedge core_clk) disable iff (~rst_l_combined)
        (rvtop_wrapper.rvtop.veer.lsu.dccm_wr_rdbk_pend_ff &&
         ~rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_resolve)
        |=> rvtop_wrapper.rvtop.veer.lsu.dccm_wr_rdbk_pend_ff;
    endproperty
    assert_dccm_wr_rdbk_pend_retained_on_defer: assert property (p_dccm_wr_rdbk_pend_retained_on_defer)
        else $fatal(1, "[SVA] WR_SYS_002B/003B: dccm_wr_rdbk_pend_ff dropped while deferred");

    // WR_PIPE_007: Whenever a D-stage CPU load is squashed by a pipeline flush (`flush_m_up`)
    // or decode cancel (`~dec_i0_decode_d`) and no DMA request is active, `dccm_wr_rdbk_snoop_lo/hi`
    // must remain deasserted (`1'b0`) so a cancelled D-stage load never falsely resolves readback.
    property p_dccm_wr_rdbk_no_flushed_snoop;
        @(posedge core_clk) disable iff (~rst_l_combined)
        (rvtop_wrapper.rvtop.veer.lsu.dccm_wr_rdbk_pend_ff &&
         (rvtop_wrapper.rvtop.veer.lsu.lsu_lsc_ctl.flush_m_up ||
          ~rvtop_wrapper.rvtop.veer.lsu.lsu_p.valid) &&
         ~rvtop_wrapper.rvtop.veer.lsu.dma_dccm_req)
        |-> (~rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_snoop_lo &&
             ~rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_snoop_hi);
    endproperty
    assert_dccm_wr_rdbk_no_flushed_snoop: assert property (p_dccm_wr_rdbk_no_flushed_snoop)
        else $fatal(1, "[SVA] WR_PIPE_007: Cancelled/flushed D-stage load falsely asserted dccm_wr_rdbk_snoop_lo/hi");

    // WR_XFEAT_003: Whenever `dccm_wr_rdbk_pend_ff` is asserted, `lsu_active` and `active_state`
    // must remain asserted (`1'b1`) and `halt_state` / `pause_state` must remain deasserted (`1'b0`),
    // preventing `active_l2clk` / `active_clk` from gating before the write-readback check resolves.
    property p_dccm_wr_rdbk_clk_gate_interlock;
        @(posedge core_clk) disable iff (~rst_l_combined)
        rvtop_wrapper.rvtop.veer.lsu.dccm_wr_rdbk_pend_ff
        |-> (rvtop_wrapper.rvtop.veer.lsu_active &&
             rvtop_wrapper.rvtop.veer.active_state &&
             ~rvtop_wrapper.rvtop.veer.halt_state &&
             ~rvtop_wrapper.rvtop.veer.pause_state);
    endproperty
    assert_dccm_wr_rdbk_clk_gate_interlock: assert property (p_dccm_wr_rdbk_clk_gate_interlock)
        else $fatal(1, "[SVA] WR_XFEAT_003: Core entered halt/pause or gated active_state while dccm_wr_rdbk_pend_ff=1");

    // WR_FI_005: During autonomous DMA co-simulation fuzzing without fault injection,
    // `dccm_write_readback_error` must never assert falsely.
    property p_dccm_wr_rdbk_fuzz_zero_fp;
        @(posedge core_clk) disable iff (~rst_l_combined)
        (fuzz_dma_en && ~fuzz_fault_en && ~chaos_fault_in_flight &&
         ~dccm_wr_skip_armed && ~rdbk_addr_flip_armed && ~rdbk_ecc_snoop_flip_armed)
        |-> ~rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_readback_error;
    endproperty
    assert_dccm_wr_rdbk_fuzz_zero_fp: assert property (p_dccm_wr_rdbk_fuzz_zero_fp)
        else $fatal(1, "[SVA] WR_FI_005: Spurious dccm_write_readback_error during zero-fault co-simulation fuzzing");

    // Phase B Chaos Monkey Scoreboard: Every fault injected on an armed store must assert
    // `dccm_write_readback_error` when its write-readback window resolves (`dccm_wr_rdbk_active`).
    property p_dccm_wr_rdbk_chaos_scoreboard;
        @(posedge core_clk) disable iff (~rst_l_combined)
        (chaos_fault_in_flight && rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_rdbk_active)
        |-> rvtop_wrapper.rvtop.veer.lsu.dccm_ctl.dccm_wr_readback_error;
    endproperty
    assert_dccm_wr_rdbk_chaos_scoreboard: assert property (p_dccm_wr_rdbk_chaos_scoreboard)
        else $fatal(1, "[SVA] Phase B Chaos Scoreboard: Injected write fault was missed by dccm_wr_readback_error");

`ifdef RV_LOCKSTEP_ENABLE
    // WR_XFEAT_002 (DCLS Delay Pipeline Alignment): When `pt.LOCKSTEP_DELAY > 0`, the delayed main-core
    // outputs feeding the lockstep comparator must exactly equal the main-core outputs delayed by
    // `pt.LOCKSTEP_DELAY` cycles across `dccm_write_readback_error`, `dmi_reg_rdata`, and `MFDC.dwrd`.
    if (pt.LOCKSTEP_DELAY > 0) begin : gen_dcls_rdbk_delay_sva
        property p_dcls_rdbk_delay_pipe;
            @(posedge core_clk) disable iff (~rst_l_combined || ~rvtop_wrapper.rvtop.lockstep.rst_n)
            (rvtop_wrapper.rvtop.lockstep.delayed_main_core_outputs.dccm_write_readback_error ==
             $past(rvtop_wrapper.rvtop.lockstep.main_core_outputs.dccm_write_readback_error, pt.LOCKSTEP_DELAY)) &&
            (rvtop_wrapper.rvtop.lockstep.delayed_main_core_outputs.dmi_reg_rdata ==
             $past(rvtop_wrapper.rvtop.lockstep.main_core_outputs.dmi_reg_rdata, pt.LOCKSTEP_DELAY)) &&
            (rvtop_wrapper.rvtop.lockstep.delayed_main_core_outputs.dec_tlu_dccm_wr_readback_disable ==
             $past(rvtop_wrapper.rvtop.lockstep.main_core_outputs.dec_tlu_dccm_wr_readback_disable, pt.LOCKSTEP_DELAY));
        endproperty
        assert_dcls_rdbk_delay_pipe: assert property (p_dcls_rdbk_delay_pipe)
            else $fatal(1, "[SVA] WR_XFEAT_002: DCLS delay pipeline misalignment on write-readback signals");
    end

    // WR_XFEAT_002 (DCLS Symmetric / No-Fault Equivalence): Outside intentional asymmetric lockstep
    // fault injection (`~rdbk_dcls_asym_mode`), the delayed main core and shadow core must compute
    // identical `dccm_write_readback_error`, `dmi_reg_rdata` (including `0x48`-`0x4A`), and `MFDC.dwrd`
    // outputs on every cycle.
    property p_dcls_rdbk_sym_equiv;
        @(posedge core_clk) disable iff (~rst_l_combined || ~rvtop_wrapper.rvtop.lockstep.rst_n ||
                                         rdbk_dcls_asym_mode || inject_veer_in_dist || inject_lockstep_in_dist)
        (rvtop_wrapper.rvtop.lockstep.delayed_main_core_outputs.dccm_write_readback_error ==
         rvtop_wrapper.rvtop.lockstep.shadow_core_outputs.dccm_write_readback_error) &&
        (rvtop_wrapper.rvtop.lockstep.delayed_main_core_outputs.dmi_reg_rdata ==
         rvtop_wrapper.rvtop.lockstep.shadow_core_outputs.dmi_reg_rdata) &&
        (rvtop_wrapper.rvtop.lockstep.delayed_main_core_outputs.dec_tlu_dccm_wr_readback_disable ==
         rvtop_wrapper.rvtop.lockstep.shadow_core_outputs.dec_tlu_dccm_wr_readback_disable);
    endproperty
    assert_dcls_rdbk_sym_equiv: assert property (p_dcls_rdbk_sym_equiv)
        else $fatal(1, "[SVA] WR_XFEAT_002: DCLS symmetric/no-fault equivalence violated on write-readback signals");

    // WR_XFEAT_002 (DCLS Directional Mismatch Detection): Whenever either side of the delayed lockstep
    // comparator diverges on `dccm_write_readback_error`, `dmi_reg_rdata`, or `MFDC.dwrd` while detection
    // is enabled, `corruption_detected_o` must assert on the same clock cycle.
    property p_dcls_rdbk_mismatch_detected;
        @(posedge core_clk) disable iff (~rst_l_combined || ~rvtop_wrapper.rvtop.lockstep.rst_n ||
                                         (disable_corruption_detection_i != el2_mubi_pkg::El2MuBiFalse) ||
                                         (rvtop_wrapper.rvtop.lockstep.dbg_detected != el2_mubi_pkg::El2MuBiFalse))
        ((rvtop_wrapper.rvtop.lockstep.delayed_main_core_outputs.dccm_write_readback_error !=
          rvtop_wrapper.rvtop.lockstep.shadow_core_outputs.dccm_write_readback_error) ||
         (rvtop_wrapper.rvtop.lockstep.delayed_main_core_outputs.dmi_reg_rdata !=
          rvtop_wrapper.rvtop.lockstep.shadow_core_outputs.dmi_reg_rdata) ||
         (rvtop_wrapper.rvtop.lockstep.delayed_main_core_outputs.dec_tlu_dccm_wr_readback_disable !=
          rvtop_wrapper.rvtop.lockstep.shadow_core_outputs.dec_tlu_dccm_wr_readback_disable))
        |-> (corruption_detected_o != el2_mubi_pkg::El2MuBiFalse);
    endproperty
    assert_dcls_rdbk_mismatch_detected: assert property (p_dcls_rdbk_mismatch_detected)
        else $fatal(1, "[SVA] WR_XFEAT_002: DCLS comparator failed to assert corruption_detected_o on write-readback mismatch");
`endif
`endif
`endif
`ifdef RV_LOCKSTEP_ENABLE
// Injected values should be randomized & it should be ensured that they're different
// to what's their current value
    always@(inject_lockstep_in_dist,    inject_veer_in_dist, clear_inject_in_dist,
            inject_lockstep_in_dist_no, inject_veer_in_dist_no) begin: inject_corruption
        if (inject_lockstep_in_dist) begin: inject_lockstep_corruption
            `ifdef RV_ASSERT_OR_VERILATOR
                force `LOCKSTEP_CONST_DELAY_ASSERT_DISABLE = '1;
            `endif
            case (inject_lockstep_in_dist_no)
                0: force `LOCKSTEP.rst_vec = '1;
                1: force `LOCKSTEP.nmi_int = '1;
                2: force `LOCKSTEP.nmi_vec = '1;
                3: force `LOCKSTEP.i_cpu_halt_req = '1;
                4: force `LOCKSTEP.i_cpu_run_req = '1;
                5: force `LOCKSTEP.core_id = '1;
                6: force `LOCKSTEP.mpc_debug_halt_req = '1;
                7: force `LOCKSTEP.mpc_debug_run_req = '1;
                8: force `LOCKSTEP.mpc_reset_run_req = '1;
                9: force `LOCKSTEP.dccm_rd_data_lo = '1;
                10: force `LOCKSTEP.dccm_rd_data_hi = '1;
                12: force `LOCKSTEP.iccm_rd_data_ecc = '1;
                13: force `LOCKSTEP.ic_rd_data = '1;
                14: force `LOCKSTEP.ic_debug_rd_data = '1;
                15: force `LOCKSTEP.ictag_debug_rd_data = '1;
                18: force `LOCKSTEP.ic_rd_hit = '1;
                19: force `LOCKSTEP.ic_tag_perr = '1;
                20: force `LOCKSTEP.lsu_bus_clk_en = '1;
                21: force `LOCKSTEP.ifu_bus_clk_en = '1;
                22: force `LOCKSTEP.dbg_bus_clk_en = '1;
                23: force `LOCKSTEP.dma_bus_clk_en = '1;
                24: force `LOCKSTEP.dmi_reg_en = '1;
                25: force `LOCKSTEP.dmi_reg_addr = '1;
                26: force `LOCKSTEP.dmi_reg_wr_en = '1;
                27: force `LOCKSTEP.dmi_reg_wdata = '1;
                28: force `LOCKSTEP.extintsrc_req = '1;
                29: force `LOCKSTEP.timer_int = '1;
                30: force `LOCKSTEP.soft_int = '1;
                31: force `LOCKSTEP.scan_mode = '1;
                // --- ADDED UNCONDITIONAL FORCES ---
                32: force `LOCKSTEP_CORE.o_cpu_halt_ack = '1;
                33: force `LOCKSTEP_CORE.o_cpu_halt_status = '1;
                34: force `LOCKSTEP_CORE.o_cpu_run_ack = '1;
                35: force `LOCKSTEP_CORE.mpc_debug_halt_ack = '1;
                36: force `LOCKSTEP_CORE.mpc_debug_run_ack = '1;
                37: force `LOCKSTEP_CORE.trace_rv_i_insn_ip = '1;
                38: force `LOCKSTEP_CORE.trace_rv_i_address_ip = '1;
                39: force `LOCKSTEP_CORE.trace_rv_i_valid_ip = '1;
                40: force `LOCKSTEP_CORE.trace_rv_i_exception_ip = '1;
                41: force `LOCKSTEP_CORE.trace_rv_i_ecause_ip = '1;
                42: force `LOCKSTEP_CORE.trace_rv_i_interrupt_ip = '1;
                43: force `LOCKSTEP_CORE.trace_rv_i_tval_ip = '1;
                44: force `LOCKSTEP_CORE.dec_tlu_perfcnt0 = '1;
                45: force `LOCKSTEP_CORE.dec_tlu_perfcnt1 = '1;
                46: force `LOCKSTEP_CORE.dec_tlu_perfcnt2 = '1;
                47: force `LOCKSTEP_CORE.dec_tlu_perfcnt3 = '1;
                207: force `LOCKSTEP_CORE.dccm_clk_override = '1;
                208: force `LOCKSTEP_CORE.icm_clk_override = '1;
                209: force `LOCKSTEP_CORE.dec_tlu_dccm_wr_readback_disable = '1;
                210: force `LOCKSTEP_CORE.debug_brkpt_status = '1;
                211: force `LOCKSTEP_CORE.ic_debug_wr_data = '1;
                212: force `LOCKSTEP_CORE.ic_debug_addr = '1;
                // Keep 213/214 ordered identically to `VEER` below (`LOCKSTEP_CORE` drives only
                // `shadow_core_outputs`, whereas `VEER` drives `el2_ifu_ic_mem` SRAM).
                213: force `LOCKSTEP_CORE.ic_debug_wr_en = '1;
                214: force `LOCKSTEP_CORE.ic_debug_rd_en = '1;
                215: force `LOCKSTEP_CORE.ic_debug_tag_array = '1;
                216: force `LOCKSTEP_CORE.dmi_reg_rdata = '1;
                217: force `LOCKSTEP_CORE.dccm_write_readback_error = '1;
                // --- END ADDED UNCONDITIONAL FORCES ---
            `ifdef RV_BUILD_AXI4
                48: force `LOCKSTEP.lsu_axi_awready = '1;
                49: force `LOCKSTEP.lsu_axi_wready = '1;
                50: force `LOCKSTEP.lsu_axi_bvalid = '1;
                51: force `LOCKSTEP.lsu_axi_bresp = '1;
                52: force `LOCKSTEP.lsu_axi_bid = '1;
                53: force `LOCKSTEP.lsu_axi_arready = '0;
                54: force `LOCKSTEP.lsu_axi_rvalid = '1;
                55: force `LOCKSTEP.lsu_axi_rid = '1;
                56: force `LOCKSTEP.lsu_axi_rdata = '1;
                57: force `LOCKSTEP.lsu_axi_rresp = '1;
                58: force `LOCKSTEP.lsu_axi_rlast = '1;
                59: force `LOCKSTEP.ifu_axi_wready = '1;
                60: force `LOCKSTEP.ifu_axi_bvalid = '1;
                61: force `LOCKSTEP.ifu_axi_bresp = '1;
                62: force `LOCKSTEP.ifu_axi_bid = '1;
                63: force `LOCKSTEP.ifu_axi_arready = '1;
                64: force `LOCKSTEP.ifu_axi_rvalid = '1;
                65: force `LOCKSTEP.ifu_axi_rid = '1;
                66: force `LOCKSTEP.ifu_axi_rdata = '1;
                67: force `LOCKSTEP.ifu_axi_rresp = '1;
                68: force `LOCKSTEP.ifu_axi_rlast = '1;
                69: force `LOCKSTEP.sb_axi_awready = '1;
                70: force `LOCKSTEP.sb_axi_wready = '1;
                71: force `LOCKSTEP.sb_axi_bvalid = '1;
                72: force `LOCKSTEP.sb_axi_bresp = '1;
                73: force `LOCKSTEP.sb_axi_bid = '1;
                74: force `LOCKSTEP.sb_axi_arready = '1;
                75: force `LOCKSTEP.sb_axi_rvalid = '1;
                76: force `LOCKSTEP.sb_axi_rid = '1;
                77: force `LOCKSTEP.sb_axi_rdata = '1;
                78: force `LOCKSTEP.sb_axi_rresp = '1;
                79: force `LOCKSTEP.sb_axi_rlast = '1;
                80: force `LOCKSTEP.dma_axi_awvalid = '1;
                81: force `LOCKSTEP.dma_axi_awid = '1;
                82: force `LOCKSTEP.dma_axi_awaddr = '1;
                83: force `LOCKSTEP.dma_axi_awsize = '1;
                84: force `LOCKSTEP.dma_axi_awprot = '1;
                85: force `LOCKSTEP.dma_axi_awlen = '1;
                86: force `LOCKSTEP.dma_axi_awburst = '1;
                87: force `LOCKSTEP.dma_axi_wvalid = '1;
                88: force `LOCKSTEP.dma_axi_wdata = '1;
                89: force `LOCKSTEP.dma_axi_wstrb = '1;
                90: force `LOCKSTEP.dma_axi_wlast = '1;
                91: force `LOCKSTEP.dma_axi_bready = '1;
                92: force `LOCKSTEP.dma_axi_arvalid = '1;
                93: force `LOCKSTEP.dma_axi_arid = '1;
                94: force `LOCKSTEP.dma_axi_araddr = '1;
                95: force `LOCKSTEP.dma_axi_arsize = '1;
                96: force `LOCKSTEP.dma_axi_arprot = '1;
                97: force `LOCKSTEP.dma_axi_arlen = '1;
                98: force `LOCKSTEP.dma_axi_arburst = '1;
                99: force `LOCKSTEP.dma_axi_rready = '1;
                // --- ADDED AXI FORCES ---
                100: force `LOCKSTEP_CORE.lsu_axi_awvalid = '1;
                101: force `LOCKSTEP_CORE.lsu_axi_awid = '1;
                102: force `LOCKSTEP_CORE.lsu_axi_awaddr = '1;
                103: force `LOCKSTEP_CORE.lsu_axi_awregion = '1;
                104: force `LOCKSTEP_CORE.lsu_axi_awlen = '1;
                105: force `LOCKSTEP_CORE.lsu_axi_awsize = '1;
                106: force `LOCKSTEP_CORE.lsu_axi_awburst = '1;
                107: force `LOCKSTEP_CORE.lsu_axi_awlock = '1;
                108: force `LOCKSTEP_CORE.lsu_axi_awcache = '1;
                109: force `LOCKSTEP_CORE.lsu_axi_awprot = '1;
                110: force `LOCKSTEP_CORE.lsu_axi_awqos = '1;
                111: force `LOCKSTEP_CORE.lsu_axi_wvalid = '1;
                112: force `LOCKSTEP_CORE.lsu_axi_wdata = '1;
                113: force `LOCKSTEP_CORE.lsu_axi_wstrb = '1;
                114: force `LOCKSTEP_CORE.lsu_axi_wlast = '1;
                115: force `LOCKSTEP_CORE.lsu_axi_bready = '1;
                116: force `LOCKSTEP_CORE.lsu_axi_arvalid = '1;
                117: force `LOCKSTEP_CORE.lsu_axi_arid = '1;
                118: force `LOCKSTEP_CORE.lsu_axi_araddr = '1;
                119: force `LOCKSTEP_CORE.lsu_axi_arregion = '1;
                120: force `LOCKSTEP_CORE.lsu_axi_arlen = '1;
                121: force `LOCKSTEP_CORE.lsu_axi_arsize = '1;
                122: force `LOCKSTEP_CORE.lsu_axi_arburst = '1;
                123: force `LOCKSTEP_CORE.lsu_axi_arlock = '1;
                124: force `LOCKSTEP_CORE.lsu_axi_arcache = '1;
                125: force `LOCKSTEP_CORE.lsu_axi_arprot = '1;
                126: force `LOCKSTEP_CORE.lsu_axi_arqos = '1;
                127: force `LOCKSTEP_CORE.lsu_axi_rready = '1;
                128: force `LOCKSTEP_CORE.ifu_axi_awvalid = '1;
                129: force `LOCKSTEP_CORE.ifu_axi_awid = '1;
                130: force `LOCKSTEP_CORE.ifu_axi_awaddr = '1;
                131: force `LOCKSTEP_CORE.ifu_axi_awregion = '1;
                132: force `LOCKSTEP_CORE.ifu_axi_awlen = '1;
                133: force `LOCKSTEP_CORE.ifu_axi_awsize = '1;
                134: force `LOCKSTEP_CORE.ifu_axi_awburst = '1;
                135: force `LOCKSTEP_CORE.ifu_axi_awlock = '1;
                136: force `LOCKSTEP_CORE.ifu_axi_awcache = '1;
                137: force `LOCKSTEP_CORE.ifu_axi_awprot = '1;
                138: force `LOCKSTEP_CORE.ifu_axi_awqos = '1;
                139: force `LOCKSTEP_CORE.ifu_axi_wvalid = '1;
                140: force `LOCKSTEP_CORE.ifu_axi_wdata = '1;
                141: force `LOCKSTEP_CORE.ifu_axi_wstrb = '1;
                142: force `LOCKSTEP_CORE.ifu_axi_wlast = '1;
                143: force `LOCKSTEP_CORE.ifu_axi_bready = '1;
                144: force `LOCKSTEP_CORE.ifu_axi_arvalid = '1;
                145: force `LOCKSTEP_CORE.ifu_axi_arid = '1;
                146: force `LOCKSTEP_CORE.ifu_axi_araddr = '1;
                147: force `LOCKSTEP_CORE.ifu_axi_arregion = '1;
                148: force `LOCKSTEP_CORE.ifu_axi_arlen = '1;
                149: force `LOCKSTEP_CORE.ifu_axi_arsize = '1;
                150: force `LOCKSTEP_CORE.ifu_axi_arburst = '1;
                151: force `LOCKSTEP_CORE.ifu_axi_arlock = '1;
                152: force `LOCKSTEP_CORE.ifu_axi_arcache = '1;
                153: force `LOCKSTEP_CORE.ifu_axi_arprot = '1;
                154: force `LOCKSTEP_CORE.ifu_axi_arqos = '1;
                155: force `LOCKSTEP_CORE.ifu_axi_rready = '1;
                156: force `LOCKSTEP_CORE.sb_axi_awvalid = '1;
                157: force `LOCKSTEP_CORE.sb_axi_awid = '1;
                158: force `LOCKSTEP_CORE.sb_axi_awaddr = '1;
                159: force `LOCKSTEP_CORE.sb_axi_awregion = '1;
                160: force `LOCKSTEP_CORE.sb_axi_awlen = '1;
                161: force `LOCKSTEP_CORE.sb_axi_awsize = 3'b101;
                162: force `LOCKSTEP_CORE.sb_axi_awburst = '1;
                163: force `LOCKSTEP_CORE.sb_axi_awlock = '1;
                164: force `LOCKSTEP_CORE.sb_axi_awcache = '1;
                165: force `LOCKSTEP_CORE.sb_axi_awprot = '1;
                166: force `LOCKSTEP_CORE.sb_axi_awqos = '1;
                167: force `LOCKSTEP_CORE.sb_axi_wvalid = '1;
                168: force `LOCKSTEP_CORE.sb_axi_wdata = '1;
                169: force `LOCKSTEP_CORE.sb_axi_wstrb = 8'hF0;
                170: force `LOCKSTEP_CORE.sb_axi_wlast = '1;
                171: force `LOCKSTEP_CORE.sb_axi_bready = '1;
                172: force `LOCKSTEP_CORE.sb_axi_arvalid = '1;
                173: force `LOCKSTEP_CORE.sb_axi_arid = '1;
                174: force `LOCKSTEP_CORE.sb_axi_araddr = '1;
                175: force `LOCKSTEP_CORE.sb_axi_arregion = '1;
                176: force `LOCKSTEP_CORE.sb_axi_arlen = '1;
                177: force `LOCKSTEP_CORE.sb_axi_arsize = '1;
                178: force `LOCKSTEP_CORE.sb_axi_arburst = '1;
                179: force `LOCKSTEP_CORE.sb_axi_arlock = '1;
                180: force `LOCKSTEP_CORE.sb_axi_arcache = '1;
                181: force `LOCKSTEP_CORE.sb_axi_arprot = '1;
                182: force `LOCKSTEP_CORE.sb_axi_arqos = '1;
                183: force `LOCKSTEP_CORE.sb_axi_rready = '1;
                184: force `LOCKSTEP_CORE.dma_axi_awready = '1;
                185: force `LOCKSTEP_CORE.dma_axi_wready = '1;
                186: force `LOCKSTEP_CORE.dma_axi_bvalid = '1;
                187: force `LOCKSTEP_CORE.dma_axi_bresp = '1;
                188: force `LOCKSTEP_CORE.dma_axi_bid = '1;
                189: force `LOCKSTEP_CORE.dma_axi_arready = '1;
                190: force `LOCKSTEP_CORE.dma_axi_rvalid = '1;
                191: force `LOCKSTEP_CORE.dma_axi_rid = '1;
                192: force `LOCKSTEP_CORE.dma_axi_rdata = '1;
                193: force `LOCKSTEP_CORE.dma_axi_rresp = '1;
                194: force `LOCKSTEP_CORE.dma_axi_rlast = '1;
                // --- END ADDED AXI FORCES ---
            `endif
            `ifdef RV_BUILD_AHB_LITE
                48: force `LOCKSTEP.hrdata = '1;
                49: force `LOCKSTEP.hready = '0;
                50: force `LOCKSTEP.hresp = '1;
                51: force `LOCKSTEP.lsu_hrdata = '1;
                52: force `LOCKSTEP.lsu_hready = '1;
                53: force `LOCKSTEP.lsu_hresp = '1;
                54: force `LOCKSTEP.sb_hrdata = '1;
                55: force `LOCKSTEP.sb_hready = '1;
                56: force `LOCKSTEP.sb_hresp = '1;
                57: force `LOCKSTEP.dma_hsel = '1;
                58: force `LOCKSTEP.dma_haddr = '1;
                59: force `LOCKSTEP.dma_hburst = '1;
                60: force `LOCKSTEP.dma_hmastlock = '1;
                61: force `LOCKSTEP.dma_hprot = '1;
                62: force `LOCKSTEP.dma_hsize = '1;
                63: force `LOCKSTEP.dma_htrans = '1;
                64: force `LOCKSTEP.dma_hwrite = '1;
                65: force `LOCKSTEP.dma_hwdata = '1;
                66: force `LOCKSTEP.dma_hreadyin = '1;
                // --- ADDED AHB FORCES ---
                67: force `LOCKSTEP_CORE.haddr = '1;
                68: force `LOCKSTEP_CORE.hburst = '1;
                69: force `LOCKSTEP_CORE.hmastlock = '1;
                70: force `LOCKSTEP_CORE.hprot = '1;
                71: force `LOCKSTEP_CORE.hsize = '1;
                72: force `LOCKSTEP_CORE.htrans = '1;
                73: force `LOCKSTEP_CORE.hwrite = '1;
                74: force `LOCKSTEP_CORE.sb_haddr = '1;
                75: force `LOCKSTEP_CORE.sb_hburst = '1;
                76: force `LOCKSTEP_CORE.sb_hmastlock = '1;
                77: force `LOCKSTEP_CORE.sb_hprot = '1;
                78: force `LOCKSTEP_CORE.sb_hsize = '1;
                79: force `LOCKSTEP_CORE.sb_htrans = '1;
                80: force `LOCKSTEP_CORE.sb_hwrite = '1;
                81: force `LOCKSTEP_CORE.sb_hwdata = '1;
                82: force `LOCKSTEP_CORE.lsu_haddr = '1;
                83: force `LOCKSTEP_CORE.lsu_hburst = '1;
                84: force `LOCKSTEP_CORE.lsu_hmastlock = '1;
                85: force `LOCKSTEP_CORE.lsu_hprot = '1;
                86: force `LOCKSTEP_CORE.lsu_hsize = '1;
                87: force `LOCKSTEP_CORE.lsu_htrans = '1;
                88: force `LOCKSTEP_CORE.lsu_hwrite = '1;
                89: force `LOCKSTEP_CORE.lsu_hwdata = '1;
                90: force `LOCKSTEP_CORE.dma_hrdata = '1;
                91: force `LOCKSTEP_CORE.dma_hreadyout = '1;
                92: force `LOCKSTEP_CORE.dma_hresp = '1;
                // --- END ADDED AHB FORCES ---
            `endif

            // --- Internal State & Safety Tamper Forces (Common for AHB & AXI) ---
                200: begin
                    force `LOCKSTEP.xshadow_core.dec.arf.gpr[15].gprff.gen_ff.genblock.dff.dout[15] = 1'b1; // Force register a5 (x15) bit 15 high
                    $display("[%0t ns] [tb_top] forcing cur_gpr a5 (x15) bit 15 to 1", $time);
                end
                201: begin
                    logic [30:0] cur_pc;
                    cur_pc = `LOCKSTEP.xshadow_core.ifu.aln.q0pcff.gen_ff.genblock.dff.dout;
                    force `LOCKSTEP.xshadow_core.ifu.aln.q0pcff.gen_ff.genblock.dff.dout[14] = ~cur_pc[14]; // Flip PC bit 15 (mapped to internal dout[14])
                    $display("[%0t ns] [tb_top] forcing cur_pc", $time);
                end
                202: begin
                    logic [30:0] cur_mtvec;
                    cur_mtvec = `LOCKSTEP.xshadow_core.dec.tlu.mtvec_ff.gen_ff.genblock.dff.dout;
                    force `LOCKSTEP.xshadow_core.dec.tlu.mtvec_ff.gen_ff.genblock.dff.dout[4] = ~cur_mtvec[4]; // Flip mtvec bit 5 (mapped to internal dout[4])
                    $display("[%0t ns] [tb_top] forcing cur_mtvec", $time);
                end
                203: force `LOCKSTEP.xshadow_core.dec.tlu.mdccmect = 32'h10000004; // Force subordinate DCCM ECC threshold alert (Threshold=2, Counter=4)
                204: force `LOCKSTEP.xshadow_core.dec.tlu.miccmect = 32'h10000004; // Force subordinate ICCM ECC threshold alert (Threshold=2, Counter=4)
                205: force `LOCKSTEP.xshadow_core.dec.tlu.micect   = 32'h10000004; // Force subordinate ICache ECC threshold alert (Threshold=2, Counter=4)
            `ifdef RV_DCCM_WR_READBACK
                206: force `LOCKSTEP_CORE.lsu.dccm_ctl.dccm_wr_rdbk_data_ff = '1;  // Force subordinate readback expected data register to trigger comparator mismatch on next store
            `endif

                // --- MONITORED REGISTER FORCES (LOCKSTEP) ---
                221: force `LOCKSTEP_CORE.dec.arf.gpr[1].gprff.dout[0] = 1'b1;
                222: force `LOCKSTEP_CORE.dec.arf.gpr[2].gprff.dout[0] = 1'b1;
                223: force `LOCKSTEP_CORE.dec.arf.gpr[3].gprff.dout[0] = 1'b1;
                224: force `LOCKSTEP_CORE.dec.arf.gpr[4].gprff.dout[0] = 1'b1;
                225: force `LOCKSTEP_CORE.dec.arf.gpr[5].gprff.dout[0] = 1'b1;
                226: force `LOCKSTEP_CORE.dec.arf.gpr[6].gprff.dout[0] = 1'b1;
                227: force `LOCKSTEP_CORE.dec.arf.gpr[7].gprff.dout[0] = 1'b1;
                228: force `LOCKSTEP_CORE.dec.arf.gpr[8].gprff.dout[0] = 1'b1;
                229: force `LOCKSTEP_CORE.dec.arf.gpr[9].gprff.dout[0] = 1'b1;
                230: force `LOCKSTEP_CORE.dec.arf.gpr[10].gprff.dout[0] = 1'b1;
                231: force `LOCKSTEP_CORE.dec.arf.gpr[11].gprff.dout[0] = 1'b1;
                232: force `LOCKSTEP_CORE.dec.arf.gpr[12].gprff.dout[0] = 1'b1;
                233: force `LOCKSTEP_CORE.dec.arf.gpr[13].gprff.dout[0] = 1'b1;
                234: force `LOCKSTEP_CORE.dec.arf.gpr[14].gprff.dout[0] = 1'b1;
                235: force `LOCKSTEP_CORE.dec.arf.gpr[15].gprff.dout[0] = 1'b1;
                236: force `LOCKSTEP_CORE.dec.arf.gpr[16].gprff.dout[0] = 1'b1;
                237: force `LOCKSTEP_CORE.dec.arf.gpr[17].gprff.dout[0] = 1'b1;
                238: force `LOCKSTEP_CORE.dec.arf.gpr[18].gprff.dout[0] = 1'b1;
                239: force `LOCKSTEP_CORE.dec.arf.gpr[19].gprff.dout[0] = 1'b1;
                240: force `LOCKSTEP_CORE.dec.arf.gpr[20].gprff.dout[0] = 1'b1;
                241: force `LOCKSTEP_CORE.dec.arf.gpr[21].gprff.dout[0] = 1'b1;
                242: force `LOCKSTEP_CORE.dec.arf.gpr[22].gprff.dout[0] = 1'b1;
                243: force `LOCKSTEP_CORE.dec.arf.gpr[23].gprff.dout[0] = 1'b1;
                244: force `LOCKSTEP_CORE.dec.arf.gpr[24].gprff.dout[0] = 1'b1;
                245: force `LOCKSTEP_CORE.dec.arf.gpr[25].gprff.dout[0] = 1'b1;
                246: force `LOCKSTEP_CORE.dec.arf.gpr[26].gprff.dout[0] = 1'b1;
                247: force `LOCKSTEP_CORE.dec.arf.gpr[27].gprff.dout[0] = 1'b1;
                248: force `LOCKSTEP_CORE.dec.arf.gpr[28].gprff.dout[0] = 1'b1;
                249: force `LOCKSTEP_CORE.dec.arf.gpr[29].gprff.dout[0] = 1'b1;
                250: force `LOCKSTEP_CORE.dec.arf.gpr[30].gprff.dout[0] = 1'b1;
                251: force `LOCKSTEP_CORE.dec.arf.gpr[31].gprff.dout[0] = 1'b1;
                252: force `LOCKSTEP_CORE.dec.tlu.mepc_ff.dout[1] = 1'b1;
                253: force `LOCKSTEP_CORE.dec.tlu.mie_rf[7] = 1'b1;
                254: force `LOCKSTEP_CORE.dec.tlu.mcause_ff.dout[0] = 1'b1;
                255: force `LOCKSTEP_CORE.dec.tlu.mip_rf[7] = 1'b1;
                195: force `LOCKSTEP_CORE.dec.tlu.minstretl_bff.dout[8] = 1'b1;
                196: force `LOCKSTEP_CORE.dec.tlu.minstreth_ff.dout[0] = 1'b1;
                256: force `LOCKSTEP_CORE.dec.tlu.mscratch_ff.dout[0] = 1'b1;
                257: force `LOCKSTEP_CORE.dec.tlu.mstatus_rf[3] = 1'b0;
                258: force `LOCKSTEP_CORE.dec.tlu.mtvec_ff.dout[0] = 1'b1;
                259: force `LOCKSTEP_CORE.dec.tlu.mtval_rf[0] = 1'b1;
                260: force `LOCKSTEP_CORE.dec.tlu.mcyclel_bff.dout[8] = 1'b1;
                261: force `LOCKSTEP_CORE.dec.tlu.mrac_ff.dout[0] = 1'b1;
                262: force `LOCKSTEP_CORE.dec.tlu.mcycleh_ff.dout[0] = 1'b1;
                263: force `LOCKSTEP_CORE.dec.tlu.mtval_ff.dout[0] = 1'b1;
                default: force `LOCKSTEP.lockstep_err_injection_en_i = '1;
            endcase
        end else if (inject_veer_in_dist) begin: inject_veer_corruption
          `ifdef RV_ASSERT_OR_VERILATOR
                force `LOCKSTEP_CONST_DELAY_ASSERT_DISABLE = '1;
          `endif
          case (inject_veer_in_dist_no)
                0: force `VEER.rst_vec = '1;
                1: force `VEER.nmi_int = '1;
                2: force `VEER.nmi_vec = '1;
                3: force `VEER.i_cpu_halt_req = '1;
                4: force `VEER.i_cpu_run_req = '1;
                5: force `VEER.core_id = '1;
                6: force `VEER.mpc_debug_halt_req = '1;
                7: force `VEER.mpc_debug_run_req = '1;
                8: force `VEER.mpc_reset_run_req = '1;
                9: force `VEER.dccm_rd_data_lo = '1;
                10: force `VEER.dccm_rd_data_hi = '1;
                12: force `VEER.iccm_rd_data_ecc = '1;
                13: force `VEER.ic_rd_data = '1;
                14: force `VEER.ic_debug_rd_data = '1;
                15: force `VEER.ictag_debug_rd_data = '1;
                18: force `VEER.ic_rd_hit = '1;
                19: force `VEER.ic_tag_perr = '1;
                20: force `VEER.lsu_bus_clk_en = '1;
                21: force `VEER.ifu_bus_clk_en = '1;
                22: force `VEER.dbg_bus_clk_en = '1;
                23: force `VEER.dma_bus_clk_en = '1;
                24: force `VEER.dmi_reg_en = '1;
                25: force `VEER.dmi_reg_addr = '1;
                26: force `VEER.dmi_reg_wr_en = '1;
                27: force `VEER.dmi_reg_wdata = '1;
                28: force `VEER.extintsrc_req = '1;
                29: force `VEER.timer_int = '1;
                30: force `VEER.soft_int = '1;
                31: force `VEER.scan_mode = '1;
                // --- ADDED UNCONDITIONAL FORCES ---
                32: force `VEER.o_cpu_halt_ack = '1;
                33: force `VEER.o_cpu_halt_status = '1;
                34: force `VEER.o_cpu_run_ack = '1;
                35: force `VEER.mpc_debug_halt_ack = '1;
                36: force `VEER.mpc_debug_run_ack = '1;
                37: force `VEER.trace_rv_i_insn_ip = '1;
                38: force `VEER.trace_rv_i_address_ip = '1;
                39: force `VEER.trace_rv_i_valid_ip = '1;
                40: force `VEER.trace_rv_i_exception_ip = '1;
                41: force `VEER.trace_rv_i_ecause_ip = '1;
                42: force `VEER.trace_rv_i_interrupt_ip = '1;
                43: force `VEER.trace_rv_i_tval_ip = '1;
                44: force `VEER.dec_tlu_perfcnt0 = '1;
                45: force `VEER.dec_tlu_perfcnt1 = '1;
                46: force `VEER.dec_tlu_perfcnt2 = '1;
                47: force `VEER.dec_tlu_perfcnt3 = '1;
                207: force `VEER.dccm_clk_override = '1;
                208: force `VEER.icm_clk_override = '1;
                209: force `VEER.dec_tlu_dccm_wr_readback_disable = '1;
                210: force `VEER.debug_brkpt_status = '1;
                211: force `VEER.ic_debug_wr_data = '1;
                212: force `VEER.ic_debug_addr = '1;
                // Keep 213 (`ic_debug_wr_en`) before 214 (`ic_debug_rd_en`) so `VEER` initializes
                // `el2_ifu_ic_mem` Way 0 Bank 0 Index 0 SRAM (`71'h0`) prior to debug read in 4-state VCS.
                213: force `VEER.ic_debug_wr_en = '1;
                214: force `VEER.ic_debug_rd_en = '1;
                215: force `VEER.ic_debug_tag_array = '1;
                216: force `VEER.dmi_reg_rdata = '1;
                217: force `VEER.dccm_write_readback_error = '1;
                // --- END ADDED UNCONDITIONAL FORCES ---
            `ifdef RV_BUILD_AXI4
                48: force `VEER.lsu_axi_awready = '1;
                49: force `VEER.lsu_axi_wready = '1;
                50: force `VEER.lsu_axi_bvalid = '1;
                51: force `VEER.lsu_axi_bresp = '1;
                52: force `VEER.lsu_axi_bid = '1;
                53: force `VEER.lsu_axi_arready = '1;
                54: force `VEER.lsu_axi_rvalid = '1;
                55: force `VEER.lsu_axi_rid = '1;
                56: force `VEER.lsu_axi_rdata = '1;
                57: force `VEER.lsu_axi_rresp = '1;
                58: force `VEER.lsu_axi_rlast = '1;
                59: force `VEER.ifu_axi_wready = '1;
                60: force `VEER.ifu_axi_bvalid = '1;
                61: force `VEER.ifu_axi_bresp = '1;
                62: force `VEER.ifu_axi_bid = '1;
                63: force `VEER.ifu_axi_arready = '1;
                64: force `VEER.ifu_axi_rvalid = '1;
                65: force `VEER.ifu_axi_rid = '1;
                66: force `VEER.ifu_axi_rdata = '1;
                67: force `VEER.ifu_axi_rresp = '1;
                68: force `VEER.ifu_axi_rlast = '1;
                69: force `VEER.sb_axi_awready = '1;
                70: force `VEER.sb_axi_wready = '1;
                71: force `VEER.sb_axi_bvalid = '1;
                72: force `VEER.sb_axi_bresp = '1;
                73: force `VEER.sb_axi_bid = '1;
                74: force `VEER.sb_axi_arready = '1;
                75: force `VEER.sb_axi_rvalid = '1;
                76: force `VEER.sb_axi_rid = '1;
                77: force `VEER.sb_axi_rdata = '1;
                78: force `VEER.sb_axi_rresp = '1;
                79: force `VEER.sb_axi_rlast = '1;
                80: force `VEER.dma_axi_awvalid = '1;
                81: force `VEER.dma_axi_awid = '1;
                82: force `VEER.dma_axi_awaddr = '1;
                83: force `VEER.dma_axi_awsize = '1;
                84: force `VEER.dma_axi_awprot = '1;
                85: force `VEER.dma_axi_awlen = '1;
                86: force `VEER.dma_axi_awburst = '1;
                87: force `VEER.dma_axi_wvalid = '1;
                88: force `VEER.dma_axi_wdata = '1;
                89: force `VEER.dma_axi_wstrb = '1;
                90: force `VEER.dma_axi_wlast = '1;
                91: force `VEER.dma_axi_bready = '1;
                92: force `VEER.dma_axi_arvalid = '1;
                93: force `VEER.dma_axi_arid = '1;
                94: force `VEER.dma_axi_araddr = '1;
                95: force `VEER.dma_axi_arsize = '1;
                96: force `VEER.dma_axi_arprot = '1;
                97: force `VEER.dma_axi_arlen = '1;
                98: force `VEER.dma_axi_arburst = '1;
                99: force `VEER.dma_axi_rready = '1;
                // --- ADDED AXI FORCES ---
                100: force `VEER.lsu_axi_awvalid = '1;
                101: force `VEER.lsu_axi_awid = '1;
                102: force `VEER.lsu_axi_awaddr = '1;
                103: force `VEER.lsu_axi_awregion = '1;
                104: force `VEER.lsu_axi_awlen = '1;
                105: force `VEER.lsu_axi_awsize = '1;
                106: force `VEER.lsu_axi_awburst = '1;
                107: force `VEER.lsu_axi_awlock = '1;
                108: force `VEER.lsu_axi_awcache = '1;
                109: force `VEER.lsu_axi_awprot = '1;
                110: force `VEER.lsu_axi_awqos = '1;
                111: force `VEER.lsu_axi_wvalid = '1;
                112: force `VEER.lsu_axi_wdata = '1;
                113: force `VEER.lsu_axi_wstrb = '1;
                114: force `VEER.lsu_axi_wlast = '1;
                115: force `VEER.lsu_axi_bready = '1;
                116: force `VEER.lsu_axi_arvalid = '1;
                117: force `VEER.lsu_axi_arid = '1;
                118: force `VEER.lsu_axi_araddr = '1;
                119: force `VEER.lsu_axi_arregion = '1;
                120: force `VEER.lsu_axi_arlen = '1;
                121: force `VEER.lsu_axi_arsize = '1;
                122: force `VEER.lsu_axi_arburst = '1;
                123: force `VEER.lsu_axi_arlock = '1;
                124: force `VEER.lsu_axi_arcache = '1;
                125: force `VEER.lsu_axi_arprot = '1;
                126: force `VEER.lsu_axi_arqos = '1;
                127: force `VEER.lsu_axi_rready = '1;
                128: force `VEER.ifu_axi_awvalid = '1;
                129: force `VEER.ifu_axi_awid = '1;
                130: force `VEER.ifu_axi_awaddr = '1;
                131: force `VEER.ifu_axi_awregion = '1;
                132: force `VEER.ifu_axi_awlen = '1;
                133: force `VEER.ifu_axi_awsize = '1;
                134: force `VEER.ifu_axi_awburst = '1;
                135: force `VEER.ifu_axi_awlock = '1;
                136: force `VEER.ifu_axi_awcache = '1;
                137: force `VEER.ifu_axi_awprot = '1;
                138: force `VEER.ifu_axi_awqos = '1;
                139: force `VEER.ifu_axi_wvalid = '1;
                140: force `VEER.ifu_axi_wdata = '1;
                141: force `VEER.ifu_axi_wstrb = '1;
                142: force `VEER.ifu_axi_wlast = '1;
                143: force `VEER.ifu_axi_bready = '1;
                144: force `VEER.ifu_axi_arvalid = '1;
                145: force `VEER.ifu_axi_arid = '1;
                146: force `VEER.ifu_axi_araddr = '1;
                147: force `VEER.ifu_axi_arregion = '1;
                148: force `VEER.ifu_axi_arlen = '1;
                149: force `VEER.ifu_axi_arsize = '1;
                150: force `VEER.ifu_axi_arburst = '1;
                151: force `VEER.ifu_axi_arlock = '1;
                152: force `VEER.ifu_axi_arcache = '1;
                153: force `VEER.ifu_axi_arprot = '1;
                154: force `VEER.ifu_axi_arqos = '1;
                155: force `VEER.ifu_axi_rready = '1;
                156: force `VEER.sb_axi_awvalid = '1;
                157: force `VEER.sb_axi_awid = '1;
                158: force `VEER.sb_axi_awaddr = '1;
                159: force `VEER.sb_axi_awregion = '1;
                160: force `VEER.sb_axi_awlen = '1;
                161: force `VEER.sb_axi_awsize = 3'b101;
                162: force `VEER.sb_axi_awburst = '1;
                163: force `VEER.sb_axi_awlock = '1;
                164: force `VEER.sb_axi_awcache = '1;
                165: force `VEER.sb_axi_awprot = '1;
                166: force `VEER.sb_axi_awqos = '1;
                167: force `VEER.sb_axi_wvalid = '1;
                168: force `VEER.sb_axi_wdata = '1;
                169: force `VEER.sb_axi_wstrb = 8'hF0;
                170: force `VEER.sb_axi_wlast = '1;
                171: force `VEER.sb_axi_bready = '1;
                172: force `VEER.sb_axi_arvalid = '1;
                173: force `VEER.sb_axi_arid = '1;
                174: force `VEER.sb_axi_araddr = '1;
                175: force `VEER.sb_axi_arregion = '1;
                176: force `VEER.sb_axi_arlen = '1;
                177: force `VEER.sb_axi_arsize = '1;
                178: force `VEER.sb_axi_arburst = '1;
                179: force `VEER.sb_axi_arlock = '1;
                180: force `VEER.sb_axi_arcache = '1;
                181: force `VEER.sb_axi_arprot = '1;
                182: force `VEER.sb_axi_arqos = '1;
                183: force `VEER.sb_axi_rready = '1;
                184: force `VEER.dma_axi_awready = '1;
                185: force `VEER.dma_axi_wready = '1;
                186: force `VEER.dma_axi_bvalid = '1;
                187: force `VEER.dma_axi_bresp = '1;
                188: force `VEER.dma_axi_bid = '1;
                189: force `VEER.dma_axi_arready = '1;
                190: force `VEER.dma_axi_rvalid = '1;
                191: force `VEER.dma_axi_rid = '1;
                192: force `VEER.dma_axi_rdata = '1;
                193: force `VEER.dma_axi_rresp = '1;
                194: force `VEER.dma_axi_rlast = '1;
                // --- END ADDED AXI FORCES ---
            `endif
            `ifdef RV_BUILD_AHB_LITE
                48: force `VEER.hrdata = '1;
                49: force `VEER.hready = '1;
                50: force `VEER.hresp = '1;
                51: force `VEER.lsu_hrdata = '1;
                52: force `VEER.lsu_hready = '1;
                53: force `VEER.lsu_hresp = '1;
                54: force `VEER.sb_hrdata = '1;
                55: force `VEER.sb_hready = '1;
                56: force `VEER.sb_hresp = '1;
                57: force `VEER.dma_hsel = '1;
                58: force `VEER.dma_haddr = '1;
                59: force `VEER.dma_hburst = '1;
                60: force `VEER.dma_hmastlock = '1;
                61: force `VEER.dma_hprot = '1;
                62: force `VEER.dma_hsize = '1;
                63: force `VEER.dma_htrans = '1;
                64: force `VEER.dma_hwrite = '1;
                65: force `VEER.dma_hwdata = '1;
                66: force `VEER.dma_hreadyin = '1;
                // --- ADDED AHB FORCES ---
                67: force `VEER.haddr = '1;
                68: force `VEER.hburst = '1;
                69: force `VEER.hmastlock = '1;
                70: force `VEER.hprot = '1;
                71: force `VEER.hsize = '1;
                72: force `VEER.htrans = '1;
                73: force `VEER.hwrite = '1;
                74: force `VEER.sb_haddr = '1;
                75: force `VEER.sb_hburst = '1;
                76: force `VEER.sb_hmastlock = '1;
                77: force `VEER.sb_hprot = '1;
                78: force `VEER.sb_hsize = '1;
                79: force `VEER.sb_htrans = '1;
                80: force `VEER.sb_hwrite = '1;
                81: force `VEER.sb_hwdata = '1;
                82: force `VEER.lsu_haddr = '1;
                83: force `VEER.lsu_hburst = '1;
                84: force `VEER.lsu_hmastlock = '1;
                85: force `VEER.lsu_hprot = '1;
                86: force `VEER.lsu_hsize = '1;
                87: force `VEER.lsu_htrans = '1;
                88: force `VEER.lsu_hwrite = '1;
                89: force `VEER.lsu_hwdata = '1;
                90: force `VEER.dma_hrdata = '1;
                91: force `VEER.dma_hreadyout = '1;
                92: force `VEER.dma_hresp = '1;
                // --- END ADDED AHB FORCES ---
            `endif
                // --- MONITORED REGISTER FORCES (VEER) ---
                221: force `VEER.dec.arf.gpr[1].gprff.dout[0] = 1'b1;
                222: force `VEER.dec.arf.gpr[2].gprff.dout[0] = 1'b1;
                223: force `VEER.dec.arf.gpr[3].gprff.dout[0] = 1'b1;
                224: force `VEER.dec.arf.gpr[4].gprff.dout[0] = 1'b1;
                225: force `VEER.dec.arf.gpr[5].gprff.dout[0] = 1'b1;
                226: force `VEER.dec.arf.gpr[6].gprff.dout[0] = 1'b1;
                227: force `VEER.dec.arf.gpr[7].gprff.dout[0] = 1'b1;
                228: force `VEER.dec.arf.gpr[8].gprff.dout[0] = 1'b1;
                229: force `VEER.dec.arf.gpr[9].gprff.dout[0] = 1'b1;
                230: force `VEER.dec.arf.gpr[10].gprff.dout[0] = 1'b1;
                231: force `VEER.dec.arf.gpr[11].gprff.dout[0] = 1'b1;
                232: force `VEER.dec.arf.gpr[12].gprff.dout[0] = 1'b1;
                233: force `VEER.dec.arf.gpr[13].gprff.dout[0] = 1'b1;
                234: force `VEER.dec.arf.gpr[14].gprff.dout[0] = 1'b1;
                235: force `VEER.dec.arf.gpr[15].gprff.dout[0] = 1'b1;
                236: force `VEER.dec.arf.gpr[16].gprff.dout[0] = 1'b1;
                237: force `VEER.dec.arf.gpr[17].gprff.dout[0] = 1'b1;
                238: force `VEER.dec.arf.gpr[18].gprff.dout[0] = 1'b1;
                239: force `VEER.dec.arf.gpr[19].gprff.dout[0] = 1'b1;
                240: force `VEER.dec.arf.gpr[20].gprff.dout[0] = 1'b1;
                241: force `VEER.dec.arf.gpr[21].gprff.dout[0] = 1'b1;
                242: force `VEER.dec.arf.gpr[22].gprff.dout[0] = 1'b1;
                243: force `VEER.dec.arf.gpr[23].gprff.dout[0] = 1'b1;
                244: force `VEER.dec.arf.gpr[24].gprff.dout[0] = 1'b1;
                245: force `VEER.dec.arf.gpr[25].gprff.dout[0] = 1'b1;
                246: force `VEER.dec.arf.gpr[26].gprff.dout[0] = 1'b1;
                247: force `VEER.dec.arf.gpr[27].gprff.dout[0] = 1'b1;
                248: force `VEER.dec.arf.gpr[28].gprff.dout[0] = 1'b1;
                249: force `VEER.dec.arf.gpr[29].gprff.dout[0] = 1'b1;
                250: force `VEER.dec.arf.gpr[30].gprff.dout[0] = 1'b1;
                251: force `VEER.dec.arf.gpr[31].gprff.dout[0] = 1'b1;
                252: force `VEER.dec.tlu.mscratch_ff.dout[0] = 1'b1;
                253: force `VEER.dec.tlu.mstatus_rf[3] = 1'b0;
                254: force `VEER.dec.tlu.mtvec_ff.dout[0] = 1'b1;
                255: force `VEER.dec.tlu.mtval_rf[0] = 1'b1;
                195: force `VEER.dec.tlu.mcyclel_bff.dout[8] = 1'b1;
                196: force `VEER.dec.tlu.mrac_ff.dout[0] = 1'b1;
                197: force `VEER.dec.tlu.mcycleh_ff.dout[0] = 1'b1;
                256: force `VEER.dec.tlu.mepc_ff.dout[1] = 1'b1;
                257: force `VEER.dec.tlu.mie_rf[7] = 1'b1;
                258: force `VEER.dec.tlu.mcause_ff.dout[0] = 1'b1;
                259: force `VEER.dec.tlu.mip_rf[7] = 1'b1;
                260: force `VEER.dec.tlu.minstretl_bff.dout[8] = 1'b1;
                261: force `VEER.dec.tlu.minstreth_ff.dout[0] = 1'b1;
                262: force `VEER.dec.tlu.mtval_ff.dout[0] = 1'b1;
            `ifdef RV_DCCM_WR_READBACK
                206: force `VEER.lsu.dccm_ctl.dccm_wr_rdbk_data_ff = '1;  // Force main-core readback expected data register to trigger delayed comparator mismatch on next store
            `endif
                default: force `LOCKSTEP.lockstep_err_injection_en_i = '1;
            endcase
        end
        if (clear_inject_in_dist) begin : clear_err_injection
            `ifdef RV_ASSERT_OR_VERILATOR
                release `LOCKSTEP_CONST_DELAY_ASSERT_DISABLE;
            `endif
            force `LOCKSTEP.rst_vec = reset_vector[31:1];
            release `LOCKSTEP.nmi_int;
            force `LOCKSTEP.nmi_vec = nmi_vector[31:1];
            release `LOCKSTEP.i_cpu_halt_req;
            release `LOCKSTEP.i_cpu_run_req;
            release `LOCKSTEP.core_id;
            release `LOCKSTEP.mpc_debug_halt_req;
            release `LOCKSTEP.mpc_debug_run_req;
            release `LOCKSTEP.mpc_reset_run_req;
            release `LOCKSTEP.dccm_rd_data_lo;
            release `LOCKSTEP.dccm_rd_data_hi;
            release `LOCKSTEP.iccm_rd_data_ecc;
            release `LOCKSTEP.ic_rd_data;
            release `LOCKSTEP.ic_debug_rd_data;
            release `LOCKSTEP.ictag_debug_rd_data;
            release `LOCKSTEP.ic_rd_hit;
            release `LOCKSTEP.ic_tag_perr;
            release `LOCKSTEP.lsu_bus_clk_en;
            release `LOCKSTEP.ifu_bus_clk_en;
            release `LOCKSTEP.dbg_bus_clk_en;
            release `LOCKSTEP.dma_bus_clk_en;
            release `LOCKSTEP.dmi_reg_en;
            release `LOCKSTEP.dmi_reg_addr;
            release `LOCKSTEP.dmi_reg_wr_en;
            release `LOCKSTEP.dmi_reg_wdata;
            release `LOCKSTEP.extintsrc_req;
            release `LOCKSTEP.timer_int;
            release `LOCKSTEP.soft_int;
            release `LOCKSTEP.scan_mode;
            // --- ADDED UNCONDITIONAL RELEASES ---
            release `LOCKSTEP_CORE.o_cpu_halt_ack;
            release `LOCKSTEP_CORE.o_cpu_halt_status;
            release `LOCKSTEP_CORE.o_cpu_run_ack;
            release `LOCKSTEP_CORE.mpc_debug_halt_ack;
            release `LOCKSTEP_CORE.mpc_debug_run_ack;
            release `LOCKSTEP_CORE.trace_rv_i_insn_ip;
            release `LOCKSTEP_CORE.trace_rv_i_address_ip;
            release `LOCKSTEP_CORE.trace_rv_i_valid_ip;
            release `LOCKSTEP_CORE.trace_rv_i_exception_ip;
            release `LOCKSTEP_CORE.trace_rv_i_ecause_ip;
            release `LOCKSTEP_CORE.trace_rv_i_interrupt_ip;
            release `LOCKSTEP_CORE.trace_rv_i_tval_ip;
            release `LOCKSTEP_CORE.dec_tlu_perfcnt0;
            release `LOCKSTEP_CORE.dec_tlu_perfcnt1;
            release `LOCKSTEP_CORE.dec_tlu_perfcnt2;
            release `LOCKSTEP_CORE.dec_tlu_perfcnt3;
            release `LOCKSTEP_CORE.dccm_clk_override;
            release `LOCKSTEP_CORE.icm_clk_override;
            release `LOCKSTEP_CORE.dec_tlu_dccm_wr_readback_disable;
            release `LOCKSTEP_CORE.debug_brkpt_status;
            release `LOCKSTEP_CORE.ic_debug_wr_data;
            release `LOCKSTEP_CORE.ic_debug_addr;
            release `LOCKSTEP_CORE.ic_debug_wr_en;
            release `LOCKSTEP_CORE.ic_debug_rd_en;
            release `LOCKSTEP_CORE.ic_debug_tag_array;
            release `LOCKSTEP_CORE.dmi_reg_rdata;
            release `LOCKSTEP_CORE.dccm_write_readback_error;
            // --- END ADDED UNCONDITIONAL RELEASES ---
        `ifdef RV_BUILD_AXI4
            release `LOCKSTEP.lsu_axi_awready;
            release `LOCKSTEP.lsu_axi_wready;
            release `LOCKSTEP.lsu_axi_bvalid;
            release `LOCKSTEP.lsu_axi_bresp;
            release `LOCKSTEP.lsu_axi_bid;
            release `LOCKSTEP.lsu_axi_arready;
            release `LOCKSTEP.lsu_axi_rvalid;
            release `LOCKSTEP.lsu_axi_rid;
            release `LOCKSTEP.lsu_axi_rdata;
            release `LOCKSTEP.lsu_axi_rresp;
            release `LOCKSTEP.lsu_axi_rlast;
            release `LOCKSTEP.ifu_axi_wready;
            release `LOCKSTEP.ifu_axi_bvalid;
            release `LOCKSTEP.ifu_axi_bresp;
            release `LOCKSTEP.ifu_axi_bid;
            release `LOCKSTEP.ifu_axi_arready;
            release `LOCKSTEP.ifu_axi_rvalid;
            release `LOCKSTEP.ifu_axi_rid;
            release `LOCKSTEP.ifu_axi_rdata;
            release `LOCKSTEP.ifu_axi_rresp;
            release `LOCKSTEP.ifu_axi_rlast;
            release `LOCKSTEP.sb_axi_awready;
            release `LOCKSTEP.sb_axi_wready;
            release `LOCKSTEP.sb_axi_bvalid;
            release `LOCKSTEP.sb_axi_bresp;
            release `LOCKSTEP.sb_axi_bid;
            release `LOCKSTEP.sb_axi_arready;
            release `LOCKSTEP.sb_axi_rvalid;
            release `LOCKSTEP.sb_axi_rid;
            release `LOCKSTEP.sb_axi_rdata;
            release `LOCKSTEP.sb_axi_rresp;
            release `LOCKSTEP.sb_axi_rlast;
            release `LOCKSTEP.dma_axi_awvalid;
            release `LOCKSTEP.dma_axi_awid;
            release `LOCKSTEP.dma_axi_awaddr;
            release `LOCKSTEP.dma_axi_awsize;
            release `LOCKSTEP.dma_axi_awprot;
            release `LOCKSTEP.dma_axi_awlen;
            release `LOCKSTEP.dma_axi_awburst;
            release `LOCKSTEP.dma_axi_wvalid;
            release `LOCKSTEP.dma_axi_wdata;
            release `LOCKSTEP.dma_axi_wstrb;
            release `LOCKSTEP.dma_axi_wlast;
            release `LOCKSTEP.dma_axi_bready;
            release `LOCKSTEP.dma_axi_arvalid;
            release `LOCKSTEP.dma_axi_arid;
            release `LOCKSTEP.dma_axi_araddr;
            release `LOCKSTEP.dma_axi_arsize;
            release `LOCKSTEP.dma_axi_arprot;
            release `LOCKSTEP.dma_axi_arlen;
            release `LOCKSTEP.dma_axi_arburst;
            release `LOCKSTEP.dma_axi_rready;
            // --- ADDED AXI RELEASES ---
	    release `LOCKSTEP_CORE.lsu_axi_awvalid;
            release `LOCKSTEP_CORE.lsu_axi_awid;
            release `LOCKSTEP_CORE.lsu_axi_awaddr;
            release `LOCKSTEP_CORE.lsu_axi_awregion;
            release `LOCKSTEP_CORE.lsu_axi_awlen;
            release `LOCKSTEP_CORE.lsu_axi_awsize;
            release `LOCKSTEP_CORE.lsu_axi_awburst;
            release `LOCKSTEP_CORE.lsu_axi_awlock;
            release `LOCKSTEP_CORE.lsu_axi_awcache;
            release `LOCKSTEP_CORE.lsu_axi_awprot;
            release `LOCKSTEP_CORE.lsu_axi_awqos;
            release `LOCKSTEP_CORE.lsu_axi_wvalid;
            release `LOCKSTEP_CORE.lsu_axi_wdata;
            release `LOCKSTEP_CORE.lsu_axi_wstrb;
            release `LOCKSTEP_CORE.lsu_axi_wlast;
            release `LOCKSTEP_CORE.lsu_axi_bready;
            release `LOCKSTEP_CORE.lsu_axi_arvalid;
            release `LOCKSTEP_CORE.lsu_axi_arid;
            release `LOCKSTEP_CORE.lsu_axi_araddr;
            release `LOCKSTEP_CORE.lsu_axi_arregion;
            release `LOCKSTEP_CORE.lsu_axi_arlen;
            release `LOCKSTEP_CORE.lsu_axi_arsize;
            release `LOCKSTEP_CORE.lsu_axi_arburst;
            release `LOCKSTEP_CORE.lsu_axi_arlock;
            release `LOCKSTEP_CORE.lsu_axi_arcache;
            release `LOCKSTEP_CORE.lsu_axi_arprot;
            release `LOCKSTEP_CORE.lsu_axi_arqos;
            release `LOCKSTEP_CORE.lsu_axi_rready;
            release `LOCKSTEP_CORE.ifu_axi_awvalid;
            release `LOCKSTEP_CORE.ifu_axi_awid;
            release `LOCKSTEP_CORE.ifu_axi_awaddr;
            release `LOCKSTEP_CORE.ifu_axi_awregion;
            release `LOCKSTEP_CORE.ifu_axi_awlen;
            release `LOCKSTEP_CORE.ifu_axi_awsize;
            release `LOCKSTEP_CORE.ifu_axi_awburst;
            release `LOCKSTEP_CORE.ifu_axi_awlock;
            release `LOCKSTEP_CORE.ifu_axi_awcache;
            release `LOCKSTEP_CORE.ifu_axi_awprot;
            release `LOCKSTEP_CORE.ifu_axi_awqos;
            release `LOCKSTEP_CORE.ifu_axi_wvalid;
            release `LOCKSTEP_CORE.ifu_axi_wdata;
            release `LOCKSTEP_CORE.ifu_axi_wstrb;
            release `LOCKSTEP_CORE.ifu_axi_wlast;
            release `LOCKSTEP_CORE.ifu_axi_bready;
            release `LOCKSTEP_CORE.ifu_axi_arvalid;
            release `LOCKSTEP_CORE.ifu_axi_arid;
            release `LOCKSTEP_CORE.ifu_axi_araddr;
            release `LOCKSTEP_CORE.ifu_axi_arregion;
            release `LOCKSTEP_CORE.ifu_axi_arlen;
            release `LOCKSTEP_CORE.ifu_axi_arsize;
            release `LOCKSTEP_CORE.ifu_axi_arburst;
            release `LOCKSTEP_CORE.ifu_axi_arlock;
            release `LOCKSTEP_CORE.ifu_axi_arcache;
            release `LOCKSTEP_CORE.ifu_axi_arprot;
            release `LOCKSTEP_CORE.ifu_axi_arqos;
            release `LOCKSTEP_CORE.ifu_axi_rready;
            release `LOCKSTEP_CORE.sb_axi_awvalid;
            release `LOCKSTEP_CORE.sb_axi_awid;
            release `LOCKSTEP_CORE.sb_axi_awaddr;
            release `LOCKSTEP_CORE.sb_axi_awregion;
            release `LOCKSTEP_CORE.sb_axi_awlen;
            release `LOCKSTEP_CORE.sb_axi_awsize;
            release `LOCKSTEP_CORE.sb_axi_awburst;
            release `LOCKSTEP_CORE.sb_axi_awlock;
            release `LOCKSTEP_CORE.sb_axi_awcache;
            release `LOCKSTEP_CORE.sb_axi_awprot;
            release `LOCKSTEP_CORE.sb_axi_awqos;
            release `LOCKSTEP_CORE.sb_axi_wvalid;
            release `LOCKSTEP_CORE.sb_axi_wdata;
            release `LOCKSTEP_CORE.sb_axi_wstrb;
            release `LOCKSTEP_CORE.sb_axi_wlast;
            release `LOCKSTEP_CORE.sb_axi_bready;
            release `LOCKSTEP_CORE.sb_axi_arvalid;
            release `LOCKSTEP_CORE.sb_axi_arid;
            release `LOCKSTEP_CORE.sb_axi_araddr;
            release `LOCKSTEP_CORE.sb_axi_arregion;
            release `LOCKSTEP_CORE.sb_axi_arlen;
            release `LOCKSTEP_CORE.sb_axi_arsize;
            release `LOCKSTEP_CORE.sb_axi_arburst;
            release `LOCKSTEP_CORE.sb_axi_arlock;
            release `LOCKSTEP_CORE.sb_axi_arcache;
            release `LOCKSTEP_CORE.sb_axi_arprot;
            release `LOCKSTEP_CORE.sb_axi_arqos;
            release `LOCKSTEP_CORE.sb_axi_rready;
            release `LOCKSTEP_CORE.dma_axi_awready;
            release `LOCKSTEP_CORE.dma_axi_wready;
            release `LOCKSTEP_CORE.dma_axi_bvalid;
            release `LOCKSTEP_CORE.dma_axi_bresp;
            release `LOCKSTEP_CORE.dma_axi_bid;
            release `LOCKSTEP_CORE.dma_axi_arready;
            release `LOCKSTEP_CORE.dma_axi_rvalid;
            release `LOCKSTEP_CORE.dma_axi_rid;
            release `LOCKSTEP_CORE.dma_axi_rdata;
            release `LOCKSTEP_CORE.dma_axi_rresp;
            release `LOCKSTEP_CORE.dma_axi_rlast;
            // --- END ADDED AXI RELEASES ---
        `endif
        `ifdef RV_BUILD_AHB_LITE
            release `LOCKSTEP.hrdata;
            release `LOCKSTEP.hready;
            release `LOCKSTEP.hresp;
            release `LOCKSTEP.lsu_hrdata;
            release `LOCKSTEP.lsu_hready;
            release `LOCKSTEP.lsu_hresp;
            release `LOCKSTEP.sb_hrdata;
            release `LOCKSTEP.sb_hready;
            release `LOCKSTEP.sb_hresp;
            release `LOCKSTEP.dma_hsel;
            release `LOCKSTEP.dma_haddr;
            release `LOCKSTEP.dma_hburst;
            release `LOCKSTEP.dma_hmastlock;
            release `LOCKSTEP.dma_hprot;
            release `LOCKSTEP.dma_hsize;
            release `LOCKSTEP.dma_htrans;
            release `LOCKSTEP.dma_hwrite;
            release `LOCKSTEP.dma_hwdata;
            release `LOCKSTEP.dma_hreadyin;
            // --- ADDED AHB RELEASES ---
            release `LOCKSTEP_CORE.haddr;
            release `LOCKSTEP_CORE.hburst;
            release `LOCKSTEP_CORE.hmastlock;
            release `LOCKSTEP_CORE.hprot;
            release `LOCKSTEP_CORE.hsize;
            release `LOCKSTEP_CORE.htrans;
            release `LOCKSTEP_CORE.hwrite;
            release `LOCKSTEP_CORE.sb_haddr;
            release `LOCKSTEP_CORE.sb_hburst;
            release `LOCKSTEP_CORE.sb_hmastlock;
            release `LOCKSTEP_CORE.sb_hprot;
            release `LOCKSTEP_CORE.sb_hsize;
            release `LOCKSTEP_CORE.sb_htrans;
            release `LOCKSTEP_CORE.sb_hwrite;
            release `LOCKSTEP_CORE.sb_hwdata;
            release `LOCKSTEP_CORE.lsu_haddr;
            release `LOCKSTEP_CORE.lsu_hburst;
            release `LOCKSTEP_CORE.lsu_hmastlock;
            release `LOCKSTEP_CORE.lsu_hprot;
            release `LOCKSTEP_CORE.lsu_hsize;
            release `LOCKSTEP_CORE.lsu_htrans;
            release `LOCKSTEP_CORE.lsu_hwrite;
            release `LOCKSTEP_CORE.lsu_hwdata;
            release `LOCKSTEP_CORE.dma_hrdata;
            release `LOCKSTEP_CORE.dma_hreadyout;
            release `LOCKSTEP_CORE.dma_hresp;
            // --- END ADDED AHB RELEASES ---
        `endif
            force `VEER.rst_vec = reset_vector[31:1];
            release `VEER.nmi_int;
            force `VEER.nmi_vec = nmi_vector[31:1];
            release `VEER.i_cpu_halt_req;
            release `VEER.i_cpu_run_req;
            release `VEER.core_id;
            release `VEER.mpc_debug_halt_req;
            release `VEER.mpc_debug_run_req;
            release `VEER.mpc_reset_run_req;
            release `VEER.dccm_rd_data_lo;
            release `VEER.dccm_rd_data_hi;
            release `VEER.iccm_rd_data_ecc;
            release `VEER.ic_rd_data;
            release `VEER.ic_debug_rd_data;
            release `VEER.ictag_debug_rd_data;
            release `VEER.ic_rd_hit;
            release `VEER.ic_tag_perr;
            release `VEER.lsu_bus_clk_en;
            release `VEER.ifu_bus_clk_en;
            release `VEER.dbg_bus_clk_en;
            release `VEER.dma_bus_clk_en;
            release `VEER.dmi_reg_en;
            release `VEER.dmi_reg_addr;
            release `VEER.dmi_reg_wr_en;
            release `VEER.dmi_reg_wdata;
            release `VEER.extintsrc_req;
            release `VEER.timer_int;
            release `VEER.soft_int;
            release `VEER.scan_mode;
            // --- ADDED UNCONDITIONAL RELEASES ---
            release `VEER.o_cpu_halt_ack;
            release `VEER.o_cpu_halt_status;
            release `VEER.o_cpu_run_ack;
            release `VEER.mpc_debug_halt_ack;
            release `VEER.mpc_debug_run_ack;
            release `VEER.trace_rv_i_insn_ip;
            release `VEER.trace_rv_i_address_ip;
            release `VEER.trace_rv_i_valid_ip;
            release `VEER.trace_rv_i_exception_ip;
            release `VEER.trace_rv_i_ecause_ip;
            release `VEER.trace_rv_i_interrupt_ip;
            release `VEER.trace_rv_i_tval_ip;
            release `VEER.dec_tlu_perfcnt0;
            release `VEER.dec_tlu_perfcnt1;
            release `VEER.dec_tlu_perfcnt2;
            release `VEER.dec_tlu_perfcnt3;
            release `VEER.dccm_clk_override;
            release `VEER.icm_clk_override;
            release `VEER.dec_tlu_dccm_wr_readback_disable;
            release `VEER.debug_brkpt_status;
            release `VEER.ic_debug_wr_data;
            release `VEER.ic_debug_addr;
            release `VEER.ic_debug_wr_en;
            release `VEER.ic_debug_rd_en;
            release `VEER.ic_debug_tag_array;
            release `VEER.dmi_reg_rdata;
            release `VEER.dccm_write_readback_error;
            // --- END ADDED UNCONDITIONAL RELEASES ---
        `ifdef RV_BUILD_AXI4
            release `VEER.lsu_axi_awready;
            release `VEER.lsu_axi_wready;
            release `VEER.lsu_axi_bvalid;
            release `VEER.lsu_axi_bresp;
            release `VEER.lsu_axi_bid;
            release `VEER.lsu_axi_arready;
            release `VEER.lsu_axi_rvalid;
            release `VEER.lsu_axi_rid;
            release `VEER.lsu_axi_rdata;
            release `VEER.lsu_axi_rresp;
            release `VEER.lsu_axi_rlast;
            release `VEER.ifu_axi_wready;
            release `VEER.ifu_axi_bvalid;
            release `VEER.ifu_axi_bresp;
            release `VEER.ifu_axi_bid;
            release `VEER.ifu_axi_arready;
            release `VEER.ifu_axi_rvalid;
            release `VEER.ifu_axi_rid;
            release `VEER.ifu_axi_rdata;
            release `VEER.ifu_axi_rresp;
            release `VEER.ifu_axi_rlast;
            release `VEER.sb_axi_awready;
            release `VEER.sb_axi_wready;
            release `VEER.sb_axi_bvalid;
            release `VEER.sb_axi_bresp;
            release `VEER.sb_axi_bid;
            release `VEER.sb_axi_arready;
            release `VEER.sb_axi_rvalid;
            release `VEER.sb_axi_rid;
            release `VEER.sb_axi_rdata;
            release `VEER.sb_axi_rresp;
            release `VEER.sb_axi_rlast;
            release `VEER.dma_axi_awvalid;
            release `VEER.dma_axi_awid;
            release `VEER.dma_axi_awaddr;
            release `VEER.dma_axi_awsize;
            release `VEER.dma_axi_awprot;
            release `VEER.dma_axi_awlen;
            release `VEER.dma_axi_awburst;
            release `VEER.dma_axi_wvalid;
            release `VEER.dma_axi_wdata;
            release `VEER.dma_axi_wstrb;
            release `VEER.dma_axi_wlast;
            release `VEER.dma_axi_bready;
            release `VEER.dma_axi_arvalid;
            release `VEER.dma_axi_arid;
            release `VEER.dma_axi_araddr;
            release `VEER.dma_axi_arsize;
            release `VEER.dma_axi_arprot;
            release `VEER.dma_axi_arlen;
            release `VEER.dma_axi_arburst;
            release `VEER.dma_axi_rready;
            // --- ADDED AXI RELEASES ---
            release `VEER.lsu_axi_awvalid;
            release `VEER.lsu_axi_awid;
            release `VEER.lsu_axi_awaddr;
            release `VEER.lsu_axi_awregion;
            release `VEER.lsu_axi_awlen;
            release `VEER.lsu_axi_awsize;
            release `VEER.lsu_axi_awburst;
            release `VEER.lsu_axi_awlock;
            release `VEER.lsu_axi_awcache;
            release `VEER.lsu_axi_awprot;
            release `VEER.lsu_axi_awqos;
            release `VEER.lsu_axi_wvalid;
            release `VEER.lsu_axi_wdata;
            release `VEER.lsu_axi_wstrb;
            release `VEER.lsu_axi_wlast;
            release `VEER.lsu_axi_bready;
            release `VEER.lsu_axi_arvalid;
            release `VEER.lsu_axi_arid;
            release `VEER.lsu_axi_araddr;
            release `VEER.lsu_axi_arregion;
            release `VEER.lsu_axi_arlen;
            release `VEER.lsu_axi_arsize;
            release `VEER.lsu_axi_arburst;
            release `VEER.lsu_axi_arlock;
            release `VEER.lsu_axi_arcache;
            release `VEER.lsu_axi_arprot;
            release `VEER.lsu_axi_arqos;
            release `VEER.lsu_axi_rready;
            release `VEER.ifu_axi_awvalid;
            release `VEER.ifu_axi_awid;
            release `VEER.ifu_axi_awaddr;
            release `VEER.ifu_axi_awregion;
            release `VEER.ifu_axi_awlen;
            release `VEER.ifu_axi_awsize;
            release `VEER.ifu_axi_awburst;
            release `VEER.ifu_axi_awlock;
            release `VEER.ifu_axi_awcache;
            release `VEER.ifu_axi_awprot;
            release `VEER.ifu_axi_awqos;
            release `VEER.ifu_axi_wvalid;
            release `VEER.ifu_axi_wdata;
            release `VEER.ifu_axi_wstrb;
            release `VEER.ifu_axi_wlast;
            release `VEER.ifu_axi_bready;
            release `VEER.ifu_axi_arvalid;
            release `VEER.ifu_axi_arid;
            release `VEER.ifu_axi_araddr;
            release `VEER.ifu_axi_arregion;
            release `VEER.ifu_axi_arlen;
            release `VEER.ifu_axi_arsize;
            release `VEER.ifu_axi_arburst;
            release `VEER.ifu_axi_arlock;
            release `VEER.ifu_axi_arcache;
            release `VEER.ifu_axi_arprot;
            release `VEER.ifu_axi_arqos;
            release `VEER.ifu_axi_rready;
            release `VEER.sb_axi_awvalid;
            release `VEER.sb_axi_awid;
            release `VEER.sb_axi_awaddr;
            release `VEER.sb_axi_awregion;
            release `VEER.sb_axi_awlen;
            release `VEER.sb_axi_awsize;
            release `VEER.sb_axi_awburst;
            release `VEER.sb_axi_awlock;
            release `VEER.sb_axi_awcache;
            release `VEER.sb_axi_awprot;
            release `VEER.sb_axi_awqos;
            release `VEER.sb_axi_wvalid;
            release `VEER.sb_axi_wdata;
            release `VEER.sb_axi_wstrb;
            release `VEER.sb_axi_wlast;
            release `VEER.sb_axi_bready;
            release `VEER.sb_axi_arvalid;
            release `VEER.sb_axi_arid;
            release `VEER.sb_axi_araddr;
            release `VEER.sb_axi_arregion;
            release `VEER.sb_axi_arlen;
            release `VEER.sb_axi_arsize;
            release `VEER.sb_axi_arburst;
            release `VEER.sb_axi_arlock;
            release `VEER.sb_axi_arcache;
            release `VEER.sb_axi_arprot;
            release `VEER.sb_axi_arqos;
            release `VEER.sb_axi_rready;
            release `VEER.dma_axi_awready;
            release `VEER.dma_axi_wready;
            release `VEER.dma_axi_bvalid;
            release `VEER.dma_axi_bresp;
            release `VEER.dma_axi_bid;
            release `VEER.dma_axi_arready;
            release `VEER.dma_axi_rvalid;
            release `VEER.dma_axi_rid;
            release `VEER.dma_axi_rdata;
            release `VEER.dma_axi_rresp;
            release `VEER.dma_axi_rlast;
            // --- END ADDED AXI RELEASES ---
        `endif
        `ifdef RV_BUILD_AHB_LITE
            release `VEER.hrdata;
            release `VEER.hready;
            release `VEER.hresp;
            release `VEER.lsu_hrdata;
            release `VEER.lsu_hready;
            release `VEER.lsu_hresp;
            release `VEER.sb_hrdata;
            release `VEER.sb_hready;
            release `VEER.sb_hresp;
            release `VEER.dma_hsel;
            release `VEER.dma_haddr;
            release `VEER.dma_hburst;
            release `VEER.dma_hmastlock;
            release `VEER.dma_hprot;
            release `VEER.dma_hsize;
            release `VEER.dma_htrans;
            release `VEER.dma_hwrite;
            release `VEER.dma_hwdata;
            release `VEER.dma_hreadyin;
            // --- ADDED AHB RELEASES ---
            release `VEER.haddr;
            release `VEER.hburst;
            release `VEER.hmastlock;
            release `VEER.hprot;
            release `VEER.hsize;
            release `VEER.htrans;
            release `VEER.hwrite;
            release `VEER.sb_haddr;
            release `VEER.sb_hburst;
            release `VEER.sb_hmastlock;
            release `VEER.sb_hprot;
            release `VEER.sb_hsize;
            release `VEER.sb_htrans;
            release `VEER.sb_hwrite;
            release `VEER.sb_hwdata;
            release `VEER.lsu_haddr;
            release `VEER.lsu_hburst;
            release `VEER.lsu_hmastlock;
            release `VEER.lsu_hprot;
            release `VEER.lsu_hsize;
            release `VEER.lsu_htrans;
            release `VEER.lsu_hwrite;
            release `VEER.lsu_hwdata;
            release `VEER.dma_hrdata;
            release `VEER.dma_hreadyout;
            release `VEER.dma_hresp;
            // --- END ADDED AHB RELEASES ---
        `endif
            // --- MONITORED REGISTER RELEASES ---
            release `VEER.dec.arf.gpr[1].gprff.dout[0];
            release `VEER.dec.arf.gpr[2].gprff.dout[0];
            release `VEER.dec.arf.gpr[3].gprff.dout[0];
            release `VEER.dec.arf.gpr[4].gprff.dout[0];
            release `VEER.dec.arf.gpr[5].gprff.dout[0];
            release `VEER.dec.arf.gpr[6].gprff.dout[0];
            release `VEER.dec.arf.gpr[7].gprff.dout[0];
            release `VEER.dec.arf.gpr[8].gprff.dout[0];
            release `VEER.dec.arf.gpr[9].gprff.dout[0];
            release `VEER.dec.arf.gpr[10].gprff.dout[0];
            release `VEER.dec.arf.gpr[11].gprff.dout[0];
            release `VEER.dec.arf.gpr[12].gprff.dout[0];
            release `VEER.dec.arf.gpr[13].gprff.dout[0];
            release `VEER.dec.arf.gpr[14].gprff.dout[0];
            release `VEER.dec.arf.gpr[15].gprff.dout[0];
            release `VEER.dec.arf.gpr[16].gprff.dout[0];
            release `VEER.dec.arf.gpr[17].gprff.dout[0];
            release `VEER.dec.arf.gpr[18].gprff.dout[0];
            release `VEER.dec.arf.gpr[19].gprff.dout[0];
            release `VEER.dec.arf.gpr[20].gprff.dout[0];
            release `VEER.dec.arf.gpr[21].gprff.dout[0];
            release `VEER.dec.arf.gpr[22].gprff.dout[0];
            release `VEER.dec.arf.gpr[23].gprff.dout[0];
            release `VEER.dec.arf.gpr[24].gprff.dout[0];
            release `VEER.dec.arf.gpr[25].gprff.dout[0];
            release `VEER.dec.arf.gpr[26].gprff.dout[0];
            release `VEER.dec.arf.gpr[27].gprff.dout[0];
            release `VEER.dec.arf.gpr[28].gprff.dout[0];
            release `VEER.dec.arf.gpr[29].gprff.dout[0];
            release `VEER.dec.arf.gpr[30].gprff.dout[0];
            release `VEER.dec.arf.gpr[31].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[1].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[2].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[3].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[4].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[5].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[6].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[7].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[8].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[9].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[10].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[11].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[12].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[13].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[14].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[15].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[16].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[17].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[18].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[19].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[20].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[21].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[22].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[23].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[24].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[25].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[26].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[27].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[28].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[29].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[30].gprff.dout[0];
            release `LOCKSTEP_CORE.dec.arf.gpr[31].gprff.dout[0];
            release `VEER.dec.tlu.mscratch_ff.dout[0];
            release `VEER.dec.tlu.mstatus_rf[3];
            release `VEER.dec.tlu.mtvec_ff.dout[0];
            release `VEER.dec.tlu.mtval_rf[0];
            release `VEER.dec.tlu.mcyclel_bff.dout[8];
            release `VEER.dec.tlu.mrac_ff.dout[0];
            release `VEER.dec.tlu.mcycleh_ff.dout[0];
            release `VEER.dec.tlu.mepc_ff.dout[1];
            release `VEER.dec.tlu.mie_rf[7];
            release `VEER.dec.tlu.mcause_ff.dout[0];
            release `VEER.dec.tlu.mip_rf[7];
            release `VEER.dec.tlu.minstretl_bff.dout[8];
            release `VEER.dec.tlu.minstreth_ff.dout[0];
            release `VEER.dec.tlu.mtval_ff.dout[0];
            release `LOCKSTEP_CORE.dec.tlu.mscratch_ff.dout[0];
            release `LOCKSTEP_CORE.dec.tlu.mstatus_rf[3];
            release `LOCKSTEP_CORE.dec.tlu.mtvec_ff.dout[0];
            release `LOCKSTEP_CORE.dec.tlu.mtval_rf[0];
            release `LOCKSTEP_CORE.dec.tlu.mcyclel_bff.dout[8];
            release `LOCKSTEP_CORE.dec.tlu.mrac_ff.dout[0];
            release `LOCKSTEP_CORE.dec.tlu.mcycleh_ff.dout[0];
            release `LOCKSTEP_CORE.dec.tlu.mepc_ff.dout[1];
            release `LOCKSTEP_CORE.dec.tlu.mie_rf[7];
            release `LOCKSTEP_CORE.dec.tlu.mcause_ff.dout[0];
            release `LOCKSTEP_CORE.dec.tlu.mip_rf[7];
            release `LOCKSTEP_CORE.dec.tlu.minstretl_bff.dout[8];
            release `LOCKSTEP_CORE.dec.tlu.minstreth_ff.dout[0];
            release `LOCKSTEP_CORE.dec.tlu.mtval_ff.dout[0];
            release `LOCKSTEP.lockstep_err_injection_en_i;
            release `LOCKSTEP.xshadow_core.dec.arf.gpr[15].gprff.gen_ff.genblock.dff.dout[15];
            release `LOCKSTEP.xshadow_core.ifu.aln.q0pcff.gen_ff.genblock.dff.dout[14];
            release `LOCKSTEP.xshadow_core.dec.tlu.mtvec_ff.gen_ff.genblock.dff.dout[4];
            release `LOCKSTEP.xshadow_core.dec.tlu.mdccmect;
            release `LOCKSTEP.xshadow_core.dec.tlu.miccmect;
            release `LOCKSTEP.xshadow_core.dec.tlu.micect;
        `ifdef RV_DCCM_WR_READBACK
            release `LOCKSTEP_CORE.lsu.dccm_ctl.dccm_wr_rdbk_data_ff;
            release `VEER.lsu.dccm_ctl.dccm_wr_rdbk_data_ff;
        `endif
        end
    end
`endif // RV_LOCKSTEP_ENABLE
`ifdef GATELEVEL_DUT
    initial begin
        $display("RUNNING WITH GATELEVEL_DUT");
    end
`endif

    // nmi_int must be asserted for at least two clock cycles and then deasserted for
    // at least two clock cycles - see RISC-V VeeR EL2 Programmer's Reference Manual section 2.16
    assign nmi_int = |{nmi_assert_int[3:2]};

    // Trace interface(s)
    trace_monitor_if  trace();

    // Connect trace signals
    assign trace.clk    = core_clk;
    assign trace.rst_n  = rst_l;

    assign trace.trace_insn      = trace_rv_i_insn_ip;
    assign trace.trace_address   = trace_rv_i_address_ip;
    assign trace.trace_valid     = trace_rv_i_valid_ip;
    assign trace.trace_exception = trace_rv_i_exception_ip;
    assign trace.trace_ecause    = trace_rv_i_ecause_ip;
    assign trace.trace_interrupt = trace_rv_i_interrupt_ip;
    assign trace.trace_tval      = trace_rv_i_tval_ip;


`ifndef GATELEVEL_DUT
    assign trace.gpr_wvalid = `DEC.dec_i0_wen_r;
    assign trace.gpr_waddr  = `DEC.dec_i0_waddr_r;
    assign trace.gpr_wdata  = `DEC.dec_i0_wdata_r;

    assign trace.csr_wvalid = `DEC.dec_csr_wen_r;
    assign trace.csr_waddr  = `DEC.dec_csr_wraddr_r;
    assign trace.csr_wdata  = `DEC.dec_csr_wrdata_r;

    assign trace.nonblock_load_wvalid = `DEC.dec_nonblock_load_wen;
    assign trace.nonblock_load_waddr  = `DEC.dec_nonblock_load_waddr;
    assign trace.nonblock_load_wdata  = `DEC.lsu_nonblock_load_data;

    assign trace.div_wvalid = `DEC.exu_div_wren;
    assign trace.div_waddr  = `DEC.div_waddr_wb;
    assign trace.div_wdata  = `DEC.exu_div_result;
`endif

    TraceMonitor trace_monitor;

    initial begin
        string symbols_path;
        string program_hex_path;
        string requested_mailbox_symbol;
        string trace_path;
        string line;
        logic [31:0] sym_mailbox_addr;
        integer sym_mailbox_found;
        string symbol_name;
        string symbol_type;
        integer symbols_file;
        integer scan_result;
        integer mailbox_sym_requested;
        integer test_halt;
        integer test_lsu_clk_ratio;
        logic [31:0] symbol_address;

        core_clk = 1'b0;
        rst_l = 1'b0;
        mem_signature_begin = 32'd0;
        mem_signature_end = 32'd0;
        mem_mailbox = 32'hD0580000;
        program_hex_path = "program.hex";
        i_cpu_halt_req = 1'b0;
        i_cpu_run_req = 1'b0;
        mpc_debug_halt_req = 1'b0;
        mpc_debug_run_req = 1'b0;
        lsu_bus_clk_en = 1'b1;
        test_halt = $test$plusargs("test_halt");
        test_lsu_clk_ratio = $test$plusargs("test_lsu_clk_ratio");
        mailbox_sym_requested = 0;
        sym_mailbox_found = 0;
        sym_mailbox_addr = 32'd0;

        // Keep log timestamps in ns whatever the simulation precision is
        $timeformat(-9, 0, "", 0);
        $display("\nVerilatorTB: Start of sim\n");

        if ($value$plusargs("mailbox_sym=%s", requested_mailbox_symbol))
            mailbox_sym_requested = 1;

        // +symbols=<file>: lines are "<hex addr> [<type>] <name>"; the first
        // token is the address and the last one the name (as in the C++ TB)
        if ($value$plusargs("symbols=%s", symbols_path)) begin
            symbols_file = $fopen(symbols_path, "r");
            if (symbols_file == 0)
                $fatal(1, "Error loading symbols from '%s'", symbols_path);
            while (!$feof(symbols_file)) begin
                line = "";
                scan_result = $fgets(line, symbols_file);
                if (line.len() > 0) begin
                    symbol_type = "";
                    symbol_name = "";
                    scan_result = $sscanf(line, "%h %s %s", symbol_address, symbol_type, symbol_name);
                    if (scan_result == 2) symbol_name = symbol_type;
                    if (scan_result >= 2) begin
                        if (symbol_name == "begin_signature")
                            mem_signature_begin = symbol_address;
                        else if (symbol_name == "end_signature")
                            mem_signature_end = symbol_address;
                        if (mailbox_sym_requested && symbol_name == requested_mailbox_symbol) begin
                            sym_mailbox_addr  = symbol_address;
                            sym_mailbox_found = 1;
                        end
                    end
                end
            end
            $fclose(symbols_file);
        end
        // Same precedence as the old C++ TB: +symbols < +mem_signature_* <
        // +mailbox_addr < +mailbox_sym
        scan_result = $value$plusargs("mem_signature_begin=%h", mem_signature_begin);
        scan_result = $value$plusargs("mem_signature_end=%h", mem_signature_end);
        scan_result = $value$plusargs("mailbox_addr=%h", mem_mailbox);
        if (sym_mailbox_found) mem_mailbox = sym_mailbox_addr;
        scan_result = $value$plusargs("program_hex=%s", program_hex_path);

        $display("mem_signature_begin = %08X", mem_signature_begin);
        $display("mem_signature_end   = %08X", mem_signature_end);
        $display("mem_mailbox         = %08X", mem_mailbox);

        extintsrc_req = {pt.PIC_TOTAL_INT-1{1'b0}};
        timer_int     = 0;
        soft_int      = 0;

    // tie offs
        jtag_id[31:28] = 4'b1;
        jtag_id[27:12] = '0;
        jtag_id[11:1]  = 11'h45;
        reset_vector   = `RV_RESET_VEC;
        nmi_assert_int = 0;
        nmi_vector     = 32'hee000000;

        $readmemh(program_hex_path, lmem.mem);
        $readmemh(program_hex_path, imem.mem);
`ifdef RV_BUILD_AXI4
        lmem.rdata = '0;
        lmem.rid   = '0;
        lmem.rresp = '0;
`endif
`ifndef GATELEVEL_DUT
        fd = $fopen("console.log","w");
`endif
        preload_dccm();
        preload_iccm();

`ifndef GATELEVEL_DUT
        trace_monitor = new(trace, "exec.log", "trace_port.csv");
`endif

`ifndef VERILATOR
   `ifdef VCS_DEBUG
       $fsdbDumpfile("dump.fsdb");
       $fsdbDumpvars(0, tb_top);
       $fsdbDumpMDA();
   `endif
`endif
        // +trace=<file>: VCD/FST/SAIF, depending on the Verilator trace flag
        if ($value$plusargs("trace=%s", trace_path)) begin
            $dumpfile(trace_path);
            $dumpvars(0, tb_top);
        end

        // Reset: 6 half periods low, released mid-phase (between the negedge
        // and the next posedge) so it never races with a clock edge
        #(6 * HALF_NS + HALF_NS / 2.0);
        rst_l = 1'b1;

        if (test_halt) begin
            i_cpu_halt_req = 1'b1;
            $display("[%0t ns] Waiting for halt", $time);
            wait(o_cpu_halt_ack == 1);
            i_cpu_halt_req = 1'b0;
            wait(o_cpu_halt_status == 1'b1);
            i_cpu_run_req = 1'b1;
            wait(o_cpu_run_ack == 1'b1);
            i_cpu_run_req = 1'b0;
            $display("[%0t ns] Waiting for restart", $time);
            wait(o_cpu_halt_status == 1'b0);

            mpc_debug_halt_req = 1'b1;
            $display("[%0t ns] Waiting for mpc halt", $time);
            wait(mpc_debug_halt_ack == 1'b1);
            mpc_debug_halt_req = 1'b0;
            wait(o_debug_mode_status == 1'b1);
            mpc_debug_run_req = 1'b1;
            wait(mpc_debug_run_ack == 1'b1);
            mpc_debug_run_req = 1'b0;
            $display("[%0t ns] Waiting for mpc restart", $time);
            wait(o_debug_mode_status == 1'b0);
        end

        if (test_lsu_clk_ratio) begin
            // Re-align to mid-phase: after the test_halt waits we are on a clock
            // edge, and the changes below must not race with it
            @(negedge core_clk);
            #(HALF_NS / 2.0);
            $display("[%0t ns] Testing lower clock ratio between bus master interface and core", $time);
            lsu_bus_clk_en = 1'b0;
            repeat (30) begin
                #(10 * HALF_NS);
                lsu_bus_clk_en = ~lsu_bus_clk_en;
            end
            lsu_bus_clk_en = 1'b1;
            $display("[%0t ns] Pre-start checks complete. Restarting again for normal operation.", $time);
            rst_l = 1'b0;
            #(30 * HALF_NS);
            rst_l = 1'b1;
        end
    end

    initial begin
        forever #(HALF_NS) core_clk = ~core_clk;
    end

    final $display("\nVerilatorTB: End of sim");

`ifndef VERILATOR
    initial begin
        porst_l = 1'b1;
        porst_l = #1 1'b0;
        porst_l = #10 1'b1;
    end
`else
        assign porst_l = cycleCnt > 2;
`endif

`ifdef RV_LOCKSTEP_ENABLE
    initial $display("Dual Core Lockstep enabled!");
`endif

`ifdef GATELEVEL_DUT
    `ifdef GATELEVEL_TRACE_SAIF
        /*verilator tracing_on*/
    `endif
`endif
   //=========================================================================-
   // RTL instance
   //=========================================================================-
`ifdef RV_BUILD_AHB_LITE
`ifdef RV_ICCM_ENABLE
    wire iccm_dma_ahb_32b_ovr = (iccm_dma_32b_rd_mode != 2'b00) && ~dma_hwrite &&
                                (dma_haddr[31:`RV_ICCM_BITS] == 32'(`RV_ICCM_SADR) >> `RV_ICCM_BITS);
`else
    wire iccm_dma_ahb_32b_ovr = 1'b0;
`endif
    wire [31:0] dma_haddr_eff = iccm_dma_ahb_32b_ovr ?
                                {dma_haddr[31:3], (iccm_dma_32b_rd_mode == 2'b10), 2'b00} : dma_haddr;
    wire [2:0]  dma_hsize_eff = iccm_dma_ahb_32b_ovr ? 3'b010 : dma_hsize;
`endif
`ifdef RV_BUILD_AXI4
`ifdef RV_ICCM_ENABLE
    wire iccm_dma_axi_32b_ovr = (iccm_dma_32b_rd_mode != 2'b00) &&
                                (lsu_axi_araddr[31:`RV_ICCM_BITS] == 32'(`RV_ICCM_SADR) >> `RV_ICCM_BITS);
`else
    wire iccm_dma_axi_32b_ovr = 1'b0;
`endif
    wire [31:0] dma_axi_araddr_eff = iccm_dma_axi_32b_ovr ?
                                     {lsu_axi_araddr[31:3], (iccm_dma_32b_rd_mode == 2'b10), 2'b00} : lsu_axi_araddr;
    wire [2:0]  dma_axi_arsize_eff = iccm_dma_axi_32b_ovr ? 3'b010 : lsu_axi_arsize;
`endif
veer_wrapper rvtop_wrapper (
    .rst_l                  ( rst_l_combined ),
    .dbg_rst_l              ( porst_l_combined ),
    .clk                    ( core_clk      ),
    .rst_vec                ( reset_vector[31:1]),
    .nmi_int                ( nmi_int       ),
    .nmi_vec                ( nmi_vector[31:1]),
    .jtag_id                ( jtag_id[31:1]),

`ifdef RV_BUILD_AHB_LITE
    .haddr                  ( ic_haddr      ),
    .hburst                 ( ic_hburst     ),
    .hmastlock              ( ic_hmastlock  ),
    .hprot                  ( ic_hprot      ),
    .hsize                  ( ic_hsize      ),
    .htrans                 ( ic_htrans     ),
    .hwrite                 ( ic_hwrite     ),

    .hrdata                 ( ic_hrdata[63:0]),
    .hready                 ( ic_hready     ),
    .hresp                  ( ic_hresp      ),

    //---------------------------------------------------------------
    // Debug AHB Master
    //---------------------------------------------------------------
    .sb_haddr               ( sb_haddr      ),
    .sb_hburst              ( sb_hburst     ),
    .sb_hmastlock           ( sb_hmastlock  ),
    .sb_hprot               ( sb_hprot      ),
    .sb_hsize               ( sb_hsize      ),
    .sb_htrans              ( sb_htrans     ),
    .sb_hwrite              ( sb_hwrite     ),
    .sb_hwdata              ( sb_hwdata     ),

    .sb_hrdata              ( sb_hrdata     ),
    .sb_hready              ( sb_hready     ),
    .sb_hresp               ( sb_hresp      ),

    //---------------------------------------------------------------
    // LSU AHB Master
    //---------------------------------------------------------------
    .lsu_haddr              ( lsu_haddr       ),
    .lsu_hburst             ( lsu_hburst      ),
    .lsu_hmastlock          ( lsu_hmastlock   ),
    .lsu_hprot              ( lsu_hprot       ),
    .lsu_hsize              ( lsu_hsize       ),
    .lsu_htrans             ( lsu_htrans      ),
    .lsu_hwrite             ( lsu_hwrite      ),
    .lsu_hwdata             ( lsu_hwdata      ),

    .lsu_hrdata             ( lsu_hrdata[63:0]),
    .lsu_hready             ( lsu_hready      ),
    .lsu_hresp              ( lsu_hresp       ),

    //---------------------------------------------------------------
    // DMA Slave
    //---------------------------------------------------------------
`ifdef RV_DCCM_WR_READBACK
    .dma_haddr              (tb_dma_ahb_active ? tb_dma_haddr  : dma_haddr_eff),
    .dma_hburst             (tb_dma_ahb_active ? 3'b000        : dma_hburst),
    .dma_hmastlock          (tb_dma_ahb_active ? 1'b0          : dma_hmastlock),
    .dma_hprot              (tb_dma_ahb_active ? 4'b0011       : dma_hprot),
    .dma_hsize              (tb_dma_ahb_active ? 3'b010        : dma_hsize_eff),
    .dma_htrans             (tb_dma_ahb_active ? tb_dma_htrans : dma_htrans),
    .dma_hwrite             (tb_dma_ahb_active ? tb_dma_hwrite : dma_hwrite),
    .dma_hwdata             (tb_dma_ahb_active ? tb_dma_hwdata : dma_hwdata),

    .dma_hrdata             ( dma_hrdata    ),
    .dma_hresp              ( dma_hresp     ),
    .dma_hsel               (tb_dma_ahb_active ? tb_dma_hsel   : dma_hsel),
    .dma_hreadyin           ( dma_hready_out  ),
    .dma_hreadyout          ( dma_hready_out  ),
`else
    .dma_haddr              (dma_haddr_eff),
    .dma_hburst             (dma_hburst),
    .dma_hmastlock          (dma_hmastlock),
    .dma_hprot              (dma_hprot),
    .dma_hsize              (dma_hsize_eff),
    .dma_htrans             (dma_htrans),
    .dma_hwrite             (dma_hwrite),
    .dma_hwdata             (dma_hwdata),

    .dma_hrdata             ( dma_hrdata    ),
    .dma_hresp              ( dma_hresp     ),
    .dma_hsel               ( dma_hsel      ),
    .dma_hreadyin           ( dma_hready_out  ),
    .dma_hreadyout          ( dma_hready_out  ),
`endif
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
    .lsu_axi_bresp          (lsu_axi_bresp_override),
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
    .lsu_axi_rresp          (lsu_axi_rresp_override),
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
    .ifu_axi_rresp          (ifu_axi_rresp_override),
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
`ifdef RV_DCCM_WR_READBACK
    .dma_axi_awvalid        (tb_dma_axi_active ? tb_dma_axi_awvalid : dma_axi_awvalid),
    .dma_axi_awready        (dma_axi_awready),
    .dma_axi_awid           ('0),
    .dma_axi_awaddr         (tb_dma_axi_active ? tb_dma_addr        : lsu_axi_awaddr),
    .dma_axi_awsize         (tb_dma_axi_active ? 3'b010             : lsu_axi_awsize),
    .dma_axi_awprot         (tb_dma_axi_active ? 3'b000             : lsu_axi_awprot),
    .dma_axi_awlen          (tb_dma_axi_active ? '0                 : lsu_axi_awlen),
    .dma_axi_awburst        (tb_dma_axi_active ? 2'b01              : lsu_axi_awburst),

    .dma_axi_wvalid         (tb_dma_axi_active ? tb_dma_axi_wvalid  : dma_axi_wvalid),
    .dma_axi_wready         (dma_axi_wready),
    .dma_axi_wdata          (tb_dma_axi_active ? tb_dma_wdata       : lsu_axi_wdata),
    .dma_axi_wstrb          (tb_dma_axi_active ? tb_dma_wstrb       : lsu_axi_wstrb),
    .dma_axi_wlast          (tb_dma_axi_active ? 1'b1               : lsu_axi_wlast),

    .dma_axi_bvalid         (dma_axi_bvalid),
    .dma_axi_bready         (rdbk_dma_bus_mux_en ? 1'b1            : dma_axi_bready),
    .dma_axi_bresp          (dma_axi_bresp),
    .dma_axi_bid            (),

    .dma_axi_arvalid        (tb_dma_axi_active ? tb_dma_axi_arvalid : dma_axi_arvalid),
    .dma_axi_arready        (dma_axi_arready),
    .dma_axi_arid           ('0),
    .dma_axi_araddr         (tb_dma_axi_active ? tb_dma_addr        : dma_axi_araddr_eff),
    .dma_axi_arsize         (tb_dma_axi_active ? 3'b010             : dma_axi_arsize_eff),
    .dma_axi_arprot         (tb_dma_axi_active ? 3'b000             : lsu_axi_arprot),
    .dma_axi_arlen          (tb_dma_axi_active ? '0                 : lsu_axi_arlen),
    .dma_axi_arburst        (tb_dma_axi_active ? 2'b01              : lsu_axi_arburst),

    .dma_axi_rvalid         (dma_axi_rvalid),
    .dma_axi_rready         (rdbk_dma_bus_mux_en ? 1'b1            : dma_axi_rready),
    .dma_axi_rid            (),
    .dma_axi_rdata          (dma_axi_rdata),
    .dma_axi_rresp          (dma_axi_rresp),
    .dma_axi_rlast          (dma_axi_rlast),
`else
    .dma_axi_awvalid        (dma_axi_awvalid),
    .dma_axi_awready        (dma_axi_awready),
    .dma_axi_awid           ('0),
    .dma_axi_awaddr         (lsu_axi_awaddr),
    .dma_axi_awsize         (lsu_axi_awsize),
    .dma_axi_awprot         (lsu_axi_awprot),
    .dma_axi_awlen          (lsu_axi_awlen),
    .dma_axi_awburst        (lsu_axi_awburst),


    .dma_axi_wvalid         (dma_axi_wvalid),
    .dma_axi_wready         (dma_axi_wready),
    .dma_axi_wdata          (lsu_axi_wdata),
    .dma_axi_wstrb          (lsu_axi_wstrb),
    .dma_axi_wlast          (lsu_axi_wlast),

    .dma_axi_bvalid         (dma_axi_bvalid),
    .dma_axi_bready         (dma_axi_bready),
    .dma_axi_bresp          (dma_axi_bresp),
    .dma_axi_bid            (),


    .dma_axi_arvalid        (dma_axi_arvalid),
    .dma_axi_arready        (dma_axi_arready),
    .dma_axi_arid           ('0),
    .dma_axi_araddr         (dma_axi_araddr_eff),
    .dma_axi_arsize         (dma_axi_arsize_eff),
    .dma_axi_arprot         (lsu_axi_arprot),
    .dma_axi_arlen          (lsu_axi_arlen),
    .dma_axi_arburst        (lsu_axi_arburst),

    .dma_axi_rvalid         (dma_axi_rvalid),
    .dma_axi_rready         (dma_axi_rready),
    .dma_axi_rid            (),
    .dma_axi_rdata          (dma_axi_rdata),
    .dma_axi_rresp          (dma_axi_rresp),
    .dma_axi_rlast          (dma_axi_rlast),
`endif
`endif
    .timer_int              ( timer_int ),
    .extintsrc_req          ( extintsrc_req ),

    .lsu_bus_clk_en         (lsu_bus_clk_en),// Clock ratio b/w cpu core clk & AHB master interface
    .ifu_bus_clk_en         ( 1'b1  ),// Clock ratio b/w cpu core clk & AHB master interface
    .dbg_bus_clk_en         ( 1'b1  ),// Clock ratio b/w cpu core clk & AHB Debug master interface
    .dma_bus_clk_en         ( 1'b1  ),// Clock ratio b/w cpu core clk & AHB slave interface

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

    .mpc_debug_halt_ack     ( mpc_debug_halt_ack),
    .mpc_debug_halt_req     ( mpc_debug_halt_req),
    .mpc_debug_run_ack      ( mpc_debug_run_ack),
    .mpc_debug_run_req      ( mpc_debug_run_req),
    .mpc_reset_run_req      ( 1'b1),             // Start running after reset
    .debug_brkpt_status     (debug_brkpt_status),

`ifdef RV_DCCM_WR_READBACK
    .i_cpu_halt_req         ( i_cpu_halt_req | tb_wfi_halt_req ), // Async halt req to CPU
    .o_cpu_halt_ack         ( o_cpu_halt_ack ),                   // core response to halt
    .o_cpu_halt_status      ( o_cpu_halt_status ),                // 1'b1 indicates core is halted
    .i_cpu_run_req          ( i_cpu_run_req  | tb_wfi_run_req ),  // Async restart req to CPU
`else
    .i_cpu_halt_req         ( i_cpu_halt_req ),    // Async halt req to CPU
    .o_cpu_halt_ack         ( o_cpu_halt_ack ),    // core response to halt
    .o_cpu_halt_status      ( o_cpu_halt_status ), // 1'b1 indicates core is halted
    .i_cpu_run_req          ( i_cpu_run_req ),     // Async restart req to CPU
`endif
    .o_debug_mode_status    ( o_debug_mode_status),
    .o_cpu_run_ack          ( o_cpu_run_ack ),     // Core response to run req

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

    .iccm_ecc_single_error     (),
    .iccm_ecc_double_error     (),
    .dccm_ecc_single_error     (),
    .dccm_ecc_double_error     (),
`ifdef RV_DCCM_WR_READBACK
    .dccm_write_readback_error (dccm_write_readback_error),
`else
    .dccm_write_readback_error (),
`endif

`ifdef RV_LOCKSTEP_ENABLE
    .shadow_core_trace_rv_i_insn_ip      (shadow_core_trace_rv_i_insn_ip),
    .shadow_core_trace_rv_i_address_ip   (shadow_core_trace_rv_i_address_ip),
    .shadow_core_trace_rv_i_valid_ip     (shadow_core_trace_rv_i_valid_ip),
    .shadow_core_trace_rv_i_exception_ip (shadow_core_trace_rv_i_exception_ip),
    .shadow_core_trace_rv_i_ecause_ip    (shadow_core_trace_rv_i_ecause_ip),
    .shadow_core_trace_rv_i_interrupt_ip (shadow_core_trace_rv_i_interrupt_ip),
    .shadow_core_trace_rv_i_tval_ip      (shadow_core_trace_rv_i_tval_ip),

    .disable_corruption_detection_i (disable_corruption_detection_i),
    .lockstep_err_injection_en_i    (lockstep_err_injection_en_i),
    .corruption_detected_o          (corruption_detected_o),
`endif

`ifdef RV_TRIPLE_MODULAR_REDUNDANCY_ENABLE
    .tmr_fatal              (),
    .tmr_recovery_pending   (),
    .tmr_recovery_fault     (),
    .tmr_core_fault_0       (),
    .tmr_core_fault_1       (),
    .tmr_core_fault_2       (),
    .core_active_0          (el2_mubi_pkg::El2MuBiTrue),
    .core_active_1          (el2_mubi_pkg::El2MuBiTrue),
    .core_active_2          (el2_mubi_pkg::El2MuBiTrue),
    .tmr_recovery_init      (el2_mubi_pkg::El2MuBiFalse),
`endif

    .soft_int               (soft_int),
    .core_id                ('0),
    .scan_mode              ( 1'b0 ),         // To enable scan mode
    .mbist_mode             ( 1'b0 ),        // to enable mbist

    .dmi_core_enable        (dmi_core_enable),
    .dmi_uncore_enable      (),
    .dmi_uncore_en          (),
    .dmi_uncore_wr_en       (),
    .dmi_uncore_addr        (),
    .dmi_uncore_wdata       (),
    .dmi_uncore_rdata       (),
    .dmi_active             ()

);
`ifdef GATELEVEL_DUT
    `ifdef GATELEVEL_TRACE_SAIF
        /*verilator tracing_off*/
    `endif
`endif

   //=========================================================================-
   // AHB I$ instance
   //=========================================================================-
`ifdef RV_BUILD_AHB_LITE

ahb_sif imem (
     // Inputs
     .HWDATA(64'h0),
     .HCLK(core_clk),
     .HSEL(1'b1),
     .HPROT(ic_hprot),
     .HWRITE(ic_hwrite),
     .HTRANS(ic_htrans),
     .HSIZE(ic_hsize),
     .HREADY(ic_hready),
     .HRESETn(rst_l_combined),
     .HADDR(ic_haddr),
     .HBURST(ic_hburst),

     // Outputs
     .HREADYOUT(ic_hready),
     .HRESP(ic_hresp),
     .HRDATA(ic_hrdata[63:0])
);

ahb_sif #(
    .MAX_DELAY(1),
    .MIN_DELAY(1)
)lmem(
     // Inputs
     .HCLK(core_clk),
     .HRESETn(rst_l_combined),

     .HSEL(lmem_hsel),
     .HADDR(lmem_haddr),
     .HBURST(lmem_hburst),
     .HPROT(lmem_hprot),
     .HWRITE(lmem_hwrite),
     .HWDATA(lmem_hwdata),
     .HTRANS(lmem_htrans),
     .HSIZE(lmem_hsize),
     .HREADY(lmem_hready_out),

     // Outputs
     .HREADYOUT(lmem_hready_out),
     .HRESP(lmem_hresp),
     .HRDATA(lmem_hrdata)
);

ahb_lsu_dma_bridge #(.pt(pt)) bridge (
    .clk(core_clk),
    .reset_l(rst_l_combined),

    .m_ahb_haddr(mux_haddr[31:0]),
    .m_ahb_hburst(mux_hburst),
    .m_ahb_hmastlock(mux_hmastlock),
    .m_ahb_hprot(mux_hprot[3:0]),
    .m_ahb_hsize(mux_hsize[2:0]),
    .m_ahb_htrans(mux_htrans[1:0]),
    .m_ahb_hwrite(mux_hwrite),
    .m_ahb_hwdata(mux_hwdata[63:0]),
    .m_ahb_hsel(mux_hsel),
    .m_ahb_hreadyin(mux_hready),
    .m_ahb_hrdata(mux_hrdata[63:0]),
    .m_ahb_hreadyout(mux_hreadyout),
    .m_ahb_hresp(mux_hresp),

    .s0_ahb_hsel(lmem_hsel),
    .s0_ahb_haddr(lmem_haddr),
    .s0_ahb_hburst(lmem_hburst),
    .s0_ahb_hmastlock(lmem_hmastlock),
    .s0_ahb_hprot(lmem_hprot),
    .s0_ahb_hsize(lmem_hsize),
    .s0_ahb_htrans(lmem_htrans),
    .s0_ahb_hwrite(lmem_hwrite),
    .s0_ahb_hwdata(lmem_hwdata),
    .s0_ahb_hrdata(lmem_hrdata),
    .s0_ahb_hready(lmem_hready_out),
    .s0_ahb_hresp(lmem_hresp),

    .s1_ahb_hsel(dma_hsel),
    .s1_ahb_haddr(dma_haddr),
    .s1_ahb_hburst(dma_hburst),
    .s1_ahb_hmastlock(dma_hmastlock),
    .s1_ahb_hprot(dma_hprot),
    .s1_ahb_hsize(dma_hsize),
    .s1_ahb_htrans(dma_htrans),
    .s1_ahb_hwrite(dma_hwrite),
    .s1_ahb_hwdata(dma_hwdata),
    .s1_ahb_hrdata(dma_hrdata),
`ifdef RV_DCCM_WR_READBACK
    .s1_ahb_hready(rdbk_dma_bus_mux_en ? 1'b1 : dma_hready_out),
`else
    .s1_ahb_hready(dma_hready_out),
`endif
    .s1_ahb_hresp(dma_hresp)
);
`endif // RV_BUILD_AHB_LITE

`ifdef RV_BUILD_AXI4
axi_slv #(
  .ARREADY_DELAY_MIN(1),
  .ARREADY_DELAY_MAX(1),
  .TAGW(`RV_IFU_BUS_TAG)
) imem(
    .aclk(core_clk),
    .rst_l(rst_l_combined),
    .arvalid(ifu_axi_arvalid),
    .arready(ifu_axi_arready),
    .araddr(ifu_axi_araddr),
    .arid(ifu_axi_arid),
    .arlen(ifu_axi_arlen),
    .arburst(ifu_axi_arburst),
    .arsize(ifu_axi_arsize),

    .rvalid(ifu_axi_rvalid),
    .rready(ifu_axi_rready),
    .rdata(ifu_axi_rdata),
    .rresp(ifu_axi_rresp),
    .rid(ifu_axi_rid),
    .rlast(ifu_axi_rlast),

    .awvalid(1'b0),
    .awready(),
    .awaddr('0),
    .awid('0),
    .awlen('0),
    .awburst('0),
    .awsize('0),

    .wdata('0),
    .wstrb('0),
    .wvalid(1'b0),
    .wready(),

    .bvalid(),
    .bready(1'b0),
    .bresp(),
    .bid()
);

defparam lmem.TAGW = RV_MUX_BUS_TAG;

//axi_slv #(.TAGW(`RV_LSU_BUS_TAG)) lmem(
axi_slv  lmem(
    .aclk(core_clk),
    .rst_l(rst_l_combined),
    .arvalid(lmem_axi_arvalid),
    .arready(lmem_axi_arready),
    .araddr(mux_axi_araddr),
    .arid(mux_axi_arid),
    .arlen(mux_axi_arlen),
    .arburst(mux_axi_arburst),
    .arsize(mux_axi_arsize),

    .rvalid(lmem_axi_rvalid),
    .rready(lmem_axi_rready),
    .rdata(lmem_axi_rdata),
    .rresp(lmem_axi_rresp),
    .rid(lmem_axi_rid),
    .rlast(lmem_axi_rlast),

    .awvalid(lmem_axi_awvalid),
    .awready(lmem_axi_awready),
    .awaddr(mux_axi_awaddr),
    .awid(mux_axi_awid),
    .awlen(mux_axi_awlen),
    .awburst(mux_axi_awburst),
    .awsize(mux_axi_awsize),

    .wdata(mux_axi_wdata),
    .wstrb(mux_axi_wstrb),
    .wvalid(lmem_axi_wvalid),
    .wready(lmem_axi_wready),

    .bvalid(lmem_axi_bvalid),
    .bready(lmem_axi_bready),
    .bresp(lmem_axi_bresp),
    .bid(lmem_axi_bid)
);

axi_lsu_dma_bridge # (RV_MUX_BUS_TAG, RV_MUX_BUS_TAG) bridge(
    .clk(core_clk),
    .reset_l(rst_l_combined),

    .m_arvalid(mux_axi_arvalid),
    .m_arid(mux_axi_arid),
    .m_araddr(mux_axi_araddr),
    .m_arready(mux_axi_arready),

    .m_rvalid(mux_axi_rvalid),
    .m_rready(mux_axi_rready),
    .m_rdata(mux_axi_rdata),
    .m_rid(mux_axi_rid),
    .m_rresp(mux_axi_rresp),
    .m_rlast(mux_axi_rlast),

    .m_awvalid(mux_axi_awvalid),
    .m_awid(mux_axi_awid),
    .m_awaddr(mux_axi_awaddr),
    .m_awready(mux_axi_awready),

    .m_wvalid(mux_axi_wvalid),
    .m_wready(mux_axi_wready),

    .m_bresp(mux_axi_bresp),
    .m_bvalid(mux_axi_bvalid),
    .m_bid(mux_axi_bid),
    .m_bready(mux_axi_bready),

    .s0_arvalid(lmem_axi_arvalid),
    .s0_arready(lmem_axi_arready),

    .s0_rvalid(lmem_axi_rvalid),
    .s0_rid(lmem_axi_rid),
    .s0_rresp(lmem_axi_rresp),
    .s0_rdata(lmem_axi_rdata),
    .s0_rlast(lmem_axi_rlast),
    .s0_rready(lmem_axi_rready),

    .s0_awvalid(lmem_axi_awvalid),
    .s0_awready(lmem_axi_awready),

    .s0_wvalid(lmem_axi_wvalid),
    .s0_wready(lmem_axi_wready),

    .s0_bresp(lmem_axi_bresp),
    .s0_bvalid(lmem_axi_bvalid),
    .s0_bid(lmem_axi_bid),
    .s0_bready(lmem_axi_bready),


    .s1_arvalid(dma_axi_arvalid),
    .s1_arready(dma_axi_arready),

`ifdef RV_DCCM_WR_READBACK
    .s1_rvalid(rdbk_dma_bus_mux_en ? 1'b0 : dma_axi_rvalid),
`else
    .s1_rvalid(dma_axi_rvalid),
`endif
    .s1_rresp(dma_axi_rresp),
    .s1_rdata(dma_axi_rdata),
    .s1_rlast(dma_axi_rlast),
    .s1_rready(dma_axi_rready),

    .s1_awvalid(dma_axi_awvalid),
    .s1_awready(dma_axi_awready),

    .s1_wvalid(dma_axi_wvalid),
    .s1_wready(dma_axi_wready),

    .s1_bresp(dma_axi_bresp),
`ifdef RV_DCCM_WR_READBACK
    .s1_bvalid(rdbk_dma_bus_mux_en ? 1'b0 : dma_axi_bvalid),
`else
    .s1_bvalid(dma_axi_bvalid),
`endif
    .s1_bready(dma_axi_bready)
);


`endif

`include "ccm_macros.svh"

`ifndef GATELEVEL_DUT
    // Mailbox 0xA1: set dcsr.ebreakm the way a debugger does. Halt through the
    // Debug Module, write dcsr and then x2 with abstract commands, and resume.
    // A failed dcsr write blocks the x2 write, so a nonzero x2 tells the program
    // that ebreakm is set. Each step drives one DMI write on the bus that comes
    // out of the JTAG DTM.
    int unsigned ebreakm_step;
    logic        tb_dmi_wr;
    logic [6:0]  tb_dmi_addr;
    logic [31:0] tb_dmi_wdata;

    always_comb begin
        tb_dmi_wr = 1'b1;
        case (ebreakm_step)
            1:  {tb_dmi_addr, tb_dmi_wdata} = {7'h10, 32'h0000_0001}; // dmcontrol: dmactive
            2:  {tb_dmi_addr, tb_dmi_wdata} = {7'h10, 32'h8000_0001}; // dmcontrol: haltreq
            5:  {tb_dmi_addr, tb_dmi_wdata} = {7'h04, 32'h0000_8003}; // data0: dcsr with ebreakm set
            6:  {tb_dmi_addr, tb_dmi_wdata} = {7'h17, 32'h0023_07b0}; // command: write data0 to dcsr
            26: {tb_dmi_addr, tb_dmi_wdata} = {7'h17, 32'h0023_1002}; // command: write data0 to x2
            46: {tb_dmi_addr, tb_dmi_wdata} = {7'h10, 32'h4000_0001}; // dmcontrol: resumereq
            default: begin
                tb_dmi_wr = 1'b0;
                {tb_dmi_addr, tb_dmi_wdata} = '0;
            end
        endcase
    end

    always @(negedge core_clk or negedge rst_l) begin
        if (!rst_l) begin
            release rvtop_wrapper.rvtop.dmi_en;
            release rvtop_wrapper.rvtop.dmi_wr_en;
            release rvtop_wrapper.rvtop.dmi_addr;
            release rvtop_wrapper.rvtop.dmi_wdata;
            ebreakm_step <= 0;
        end else if (ebreakm_step == 0) begin
            if (mailbox_write && (mailbox_data[7:0] == 8'hA1)) begin
                force rvtop_wrapper.rvtop.dmi_en    = tb_dmi_wr;
                force rvtop_wrapper.rvtop.dmi_wr_en = tb_dmi_wr;
                force rvtop_wrapper.rvtop.dmi_addr  = tb_dmi_addr;
                force rvtop_wrapper.rvtop.dmi_wdata = tb_dmi_wdata;
                ebreakm_step <= 1;
            end
        end else if (ebreakm_step == 3) begin
            if (`VEER.dbg.dmstatus_reg[9]) ebreakm_step <= 4; // dmstatus.allhalted, the DM takes data0 a cycle later
        end else if (ebreakm_step == 47) begin
            if (!o_debug_mode_status) begin // resumed
                release rvtop_wrapper.rvtop.dmi_en;
                release rvtop_wrapper.rvtop.dmi_wr_en;
                release rvtop_wrapper.rvtop.dmi_addr;
                release rvtop_wrapper.rvtop.dmi_wdata;
                ebreakm_step <= 0;
            end
        end else begin
            ebreakm_step <= ebreakm_step + 1;
        end
    end
`endif

`ifdef RV_DCCM_WR_READBACK
task write_dccm_word(input [31:0] addr, input [31:0] val);
`ifdef RV_DCCM_ADDR_XOR
    slam_dccm_ram(addr, {riscv_ecc32(val), val ^ {{(pt.DCCM_DATA_WIDTH-2*(pt.DCCM_BITS-2)){1'b0}}, addr[pt.DCCM_BITS-1:2], addr[pt.DCCM_BITS-1:2]}});
`else
    slam_dccm_ram(addr, val == 0 ? '0 : {riscv_ecc32(val), val});
`endif
endtask

task write_dccm_word_single_ecc_err(input [31:0] addr, input [31:0] val);
`ifdef RV_DCCM_ADDR_XOR
    slam_dccm_ram(addr, {riscv_ecc32(val), (val ^ {{(pt.DCCM_DATA_WIDTH-2*(pt.DCCM_BITS-2)){1'b0}}, addr[pt.DCCM_BITS-1:2], addr[pt.DCCM_BITS-1:2]}) ^ 32'h1});
`else
    slam_dccm_ram(addr, {riscv_ecc32(val), val ^ 32'h1});
`endif
endtask

task automatic write_dccm_ram_bank_indx(input int bank, input int indx, input [38:0] data);
`ifdef RV_DCCM_ENABLE
    case (bank)
        0: `DRAM(0)[indx] = data;
        1: `DRAM(1)[indx] = data;
`ifdef RV_DCCM_NUM_BANKS_4
        2: `DRAM(2)[indx] = data;
        3: `DRAM(3)[indx] = data;
`endif
`ifdef RV_DCCM_NUM_BANKS_8
        2: `DRAM(2)[indx] = data;
        3: `DRAM(3)[indx] = data;
        4: `DRAM(4)[indx] = data;
        5: `DRAM(5)[indx] = data;
        6: `DRAM(6)[indx] = data;
        7: `DRAM(7)[indx] = data;
`endif
        default: ;
    endcase
`endif
endtask

function automatic bit is_dccm_cell_different(input int bank, input int indx, input logic [38:0] new_codeword);
    logic [38:0] cur_val;
    cur_val = '0;
`ifdef RV_DCCM_ENABLE
    case (bank)
        0: cur_val = `DRAM(0)[indx];
        1: cur_val = `DRAM(1)[indx];
`ifdef RV_DCCM_NUM_BANKS_4
        2: cur_val = `DRAM(2)[indx];
        3: cur_val = `DRAM(3)[indx];
`endif
`ifdef RV_DCCM_NUM_BANKS_8
        2: cur_val = `DRAM(2)[indx];
        3: cur_val = `DRAM(3)[indx];
        4: cur_val = `DRAM(4)[indx];
        5: cur_val = `DRAM(5)[indx];
        6: cur_val = `DRAM(6)[indx];
        7: cur_val = `DRAM(7)[indx];
`endif
        default: cur_val = '0;
    endcase
`endif
    return (cur_val != new_codeword);
endfunction

always_comb begin
    chaos_wren_skip_active = 1'b0;
    chaos_fdata_flip_mask  = 39'h0;
    if (chaos_inject_active) begin
        case (fuzz_fault_lfsr[4:3])
            2'b00: begin
                // Write-enable (`dccm_wren`) skip when existing SRAM cell differs, else invert all bits
                if (is_dccm_cell_different(int'(chaos_target_bank),
                                           int'(el2_mem_export.dccm_addr_bank[chaos_target_bank]),
                                           {el2_mem_export.dccm_wr_ecc_bank[chaos_target_bank],
                                            el2_mem_export.dccm_wr_data_bank[chaos_target_bank]})) begin
                    chaos_wren_skip_active = 1'b1;
                end else begin
                    chaos_fdata_flip_mask  = 39'h7F_FFFF_FFFF;
                end
            end
            2'b01: begin
                // Single-bit data flip in [31:0]
                chaos_fdata_flip_mask = (39'h1 << fuzz_fault_lfsr[9:5]);
            end
            2'b10: begin
                // Multi-bit data flip in [31:0]
                chaos_fdata_flip_mask = {7'h0, (fuzz_fault_lfsr[31:16] | 16'h0003), (fuzz_fault_lfsr[15:0] ^ 16'hA5A5)};
            end
            2'b11: begin
                // ECC syndrome bit flip in [38:32]
                chaos_fdata_flip_mask = (39'h1 << (32 + (fuzz_fault_lfsr[7:5] % 7)));
            end
        endcase
    end
end
`endif

task dump_signature ();
    integer fp, i;

    $display("[%0t ns] Dumping memory signature (0x%08X - 0x%08X)...",$time,
        mem_signature_begin,
        mem_signature_end
    );

    fp = $fopen("veer.signature", "w");
    for (i=mem_signature_begin; i<mem_signature_end; i=i+4) begin

        // From DCCM
`ifdef RV_DCCM_ENABLE
        if (i >= `RV_DCCM_SADR && i < `RV_DCCM_EADR) begin
            bit[38:0] data;
            int bank, indx;
            bank = get_dccm_bank(i, indx);

            case (bank)
            0: data = `DRAM(0)[indx];
            1: data = `DRAM(1)[indx];
            `ifdef RV_DCCM_NUM_BANKS_4
            2: data = `DRAM(2)[indx];
            3: data = `DRAM(3)[indx];
            `endif
            `ifdef RV_DCCM_NUM_BANKS_8
            2: data = `DRAM(2)[indx];
            3: data = `DRAM(3)[indx];
            4: data = `DRAM(4)[indx];
            5: data = `DRAM(5)[indx];
            6: data = `DRAM(6)[indx];
            7: data = `DRAM(7)[indx];
            `endif
            endcase

`ifdef RV_DCCM_ADDR_XOR
            // DCCM address infection (see el2_lsu_dccm_ctl.sv): the RAM stores
            // (data ^ mask(word_addr)) and the core undoes it on read. This
            // backdoor read bypasses the core datapath, so un-XOR the same
            // mask here to recover the plain data for the signature.
            data[pt.DCCM_DATA_WIDTH-1:0] = data[pt.DCCM_DATA_WIDTH-1:0] ^ {{(pt.DCCM_DATA_WIDTH-2*(pt.DCCM_BITS-2)){1'b0}}, i[pt.DCCM_BITS-1:2], i[pt.DCCM_BITS-1:2]};
`endif
            $fwrite(fp, "%08X\n", data[31:0]);
        end else
`endif
        // From RAM
        begin
            $fwrite(fp, "%02X%02X%02X%02X\n",
                lmem.mem[i+3],
                lmem.mem[i+2],
                lmem.mem[i+1],
                lmem.mem[i+0]
            );
        end
    end

    $fclose(fp);
endtask

//////////////////////////////////////////////////////
// DCCM
//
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

    logic [pt.DCCM_NUM_BANKS-1:0] [pt.DCCM_FDATA_WIDTH-1:0] dccm_wdata_bitflip;
    logic [pt.DCCM_NUM_BANKS-1:0] dccm_clken_eff;
    logic [pt.DCCM_NUM_BANKS-1:0] dccm_wren_eff;
    logic [pt.DCCM_NUM_BANKS-1:0] [pt.DCCM_BITS-1:(pt.DCCM_BANK_BITS+2)] dccm_addr_eff;
    int ii;
    localparam DCCM_INDEX_DEPTH = ((pt.DCCM_SIZE)*1024)/((pt.DCCM_BYTE_WIDTH)*(pt.DCCM_NUM_BANKS));  // Depth of memory bank
    // 8 Banks, 16KB each (2048 x 72)
    always_ff @(el2_mem_export.clk) begin : inject_dccm_ecc_error
        if (~error_injection_mode.dccm_single_bit_error && ~error_injection_mode.dccm_double_bit_error) begin
            dccm_wdata_bitflip <= '{default:0};
        end else if (el2_mem_export.dccm_clken & el2_mem_export.dccm_wren_bank) begin
            for (ii=0; ii<pt.DCCM_NUM_BANKS; ii++) begin: dccm_bitflip_injection_loop
                dccm_wdata_bitflip[ii] <= get_bitflip_mask(error_injection_mode.dccm_double_bit_error);
            end
        end
    end
`ifdef RV_DCCM_WR_READBACK
    wire [pt.DCCM_NUM_BANKS-1:0] dccm_wren_bank_masked =
        dccm_wr_skip_active ? '0 :
        (el2_mem_export.dccm_wren_bank &
         ~(chaos_wren_skip_active ? (pt.DCCM_NUM_BANKS'(1'b1) << chaos_target_bank) : '0));
`else
    wire [pt.DCCM_NUM_BANKS-1:0] dccm_wren_bank_masked = el2_mem_export.dccm_wren_bank;
`endif

    for (genvar i=0; i<pt.DCCM_NUM_BANKS; i++) begin: dccm_eff_signals
        // Single-port SRAM macros share ME (clken) for both read and write accesses.
        // Gating clken via access_fault disables all memory access (reads and writes) to the bank.
        assign dccm_clken_eff[i] = error_injection_mode.dccm_access_fault ? 1'b0 : el2_mem_export.dccm_clken[i];
        assign dccm_wren_eff[i] = error_injection_mode.dccm_wren_fault ? 1'b0 : dccm_wren_bank_masked[i];
`ifdef RV_DCCM_WR_READBACK
        assign dccm_addr_eff[i] = (error_injection_mode.dccm_addr_fault ||
                                   (rdbk_addr_flip_active && el2_mem_export.dccm_wren_bank[i])) ?
                                  (el2_mem_export.dccm_addr_bank[i] ^ 1'b1) : el2_mem_export.dccm_addr_bank[i];
`else
        assign dccm_addr_eff[i] = error_injection_mode.dccm_addr_fault ? (el2_mem_export.dccm_addr_bank[i] ^ 1'b1) : el2_mem_export.dccm_addr_bank[i];
`endif
    end
    for (genvar i=0; i<pt.DCCM_NUM_BANKS; i++) begin: dccm_loop
        // Only sanitize uninitialized SRAM 'X' bits when fault injection has been activated,
        // preserving standard 4-state X-propagation checks during normal operation.
        wire [38:0] dccm_bank_fdout_clean = x_sanitizer_en ? sanitize_x(dccm_bank_fdout[i]) : dccm_bank_fdout[i];
`ifdef RV_DCCM_WR_READBACK
        assign dccm_wr_fdata_bank[i][pt.DCCM_FDATA_WIDTH-1:0] = {el2_mem_export.dccm_wr_ecc_bank[i], el2_mem_export.dccm_wr_data_bank[i]} ^ dccm_wdata_bitflip[i] ^
                                                                ((rdbk_ecc_snoop_flip_active && el2_mem_export.dccm_wren_bank[i]) ? 39'h1 : 39'h0) ^
                                                                ((chaos_inject_active && (i == chaos_target_bank)) ? chaos_fdata_flip_mask : 39'h0);
`else
        assign dccm_wr_fdata_bank[i][pt.DCCM_FDATA_WIDTH-1:0] = {el2_mem_export.dccm_wr_ecc_bank[i], el2_mem_export.dccm_wr_data_bank[i]} ^ dccm_wdata_bitflip[i];
`endif
        assign el2_mem_export.dccm_bank_dout[i] = dccm_bank_fdout_clean[31:0];
        assign el2_mem_export.dccm_bank_ecc[i] = dccm_bank_fdout_clean[38:32];

        if (DCCM_INDEX_DEPTH == 32768) begin : dccm
            ram_32768x39  dccm_bank (
                                    // Primary ports
                                    .ME(dccm_clken_eff[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(dccm_wren_eff[i]),
                                    .ADR(dccm_addr_eff[i]),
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
                                    .ME(dccm_clken_eff[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(dccm_wren_eff[i]),
                                    .ADR(dccm_addr_eff[i]),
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
                                    .ME(dccm_clken_eff[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(dccm_wren_eff[i]),
                                    .ADR(dccm_addr_eff[i]),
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
                                    .ME(dccm_clken_eff[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(dccm_wren_eff[i]),
                                    .ADR(dccm_addr_eff[i]),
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
                                    .ME(dccm_clken_eff[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(dccm_wren_eff[i]),
                                    .ADR(dccm_addr_eff[i]),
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
                                    .ME(dccm_clken_eff[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(dccm_wren_eff[i]),
                                    .ADR(dccm_addr_eff[i]),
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
                                    .ME(dccm_clken_eff[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(dccm_wren_eff[i]),
                                    .ADR(dccm_addr_eff[i]),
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
                                    .ME(dccm_clken_eff[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(dccm_wren_eff[i]),
                                    .ADR(dccm_addr_eff[i]),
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
                                    .ME(dccm_clken_eff[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(dccm_wren_eff[i]),
                                    .ADR(dccm_addr_eff[i]),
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
                                    .ME(dccm_clken_eff[i]),
                                    .CLK(el2_mem_export.clk),
                                    .WE(dccm_wren_eff[i]),
                                    .ADR(dccm_addr_eff[i]),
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

//////////////////////////////////////////////////////
// ICCM
//
if (pt.ICCM_ENABLE) begin : Gen_iccm_enable

logic [pt.ICCM_NUM_BANKS-1:0] [38:0] iccm_wdata_bitflip;
logic [pt.ICCM_NUM_BANKS-1:0] iccm_clken_eff;
logic [pt.ICCM_NUM_BANKS-1:0] iccm_wren_eff;
logic [pt.ICCM_NUM_BANKS-1:0] [pt.ICCM_BITS-1:pt.ICCM_BANK_INDEX_LO] iccm_addr_eff;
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
for (genvar i=0; i<pt.ICCM_NUM_BANKS; i++) begin: iccm_eff_signals
    // Single-port SRAM macros share ME (clken) for both read and write accesses.
    // Gating clken via access_fault disables all memory access (reads and writes) to the bank.
    assign iccm_clken_eff[i] = error_injection_mode.iccm_access_fault ? 1'b0 : el2_mem_export.iccm_clken[i];
    assign iccm_wren_eff[i] = error_injection_mode.iccm_wren_fault ? 1'b0 : el2_mem_export.iccm_wren_bank[i];
    assign iccm_addr_eff[i] = error_injection_mode.iccm_addr_fault ? (el2_mem_export.iccm_addr_bank[i] ^ 1'b1) : el2_mem_export.iccm_addr_bank[i];
end
for (genvar i=0; i<pt.ICCM_NUM_BANKS; i++) begin: iccm_loop
    // Only sanitize uninitialized SRAM 'X' bits when fault injection has been activated,
    // preserving standard 4-state X-propagation checks during normal operation.
    wire [38:0] iccm_bank_fdout_clean = x_sanitizer_en ? sanitize_x(iccm_bank_fdout[i]) : iccm_bank_fdout[i];
    assign iccm_bank_wr_fdata[i][32+pt.ICCM_ECC_WIDTH-1:0] = {el2_mem_export.iccm_bank_wr_ecc[i], el2_mem_export.iccm_bank_wr_data[i]} ^ iccm_wdata_bitflip[i];
    assign el2_mem_export.iccm_bank_dout[i] = iccm_bank_fdout_clean[31:0];
    assign el2_mem_export.iccm_bank_ecc[i] = iccm_bank_fdout_clean[32+pt.ICCM_ECC_WIDTH-1:32];

     if (pt.ICCM_INDEX_BITS == 6 ) begin : iccm
               ram_64x39 iccm_bank (
                                     // Primary ports
                                     .CLK(el2_mem_export.clk),
                                     .ME(iccm_clken_eff[i]),
                                     .WE(iccm_wren_eff[i]),
                                     .ADR(iccm_addr_eff[i]),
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
                                     .ME(iccm_clken_eff[i]),
                                     .WE(iccm_wren_eff[i]),
                                     .ADR(iccm_addr_eff[i]),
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
                                     .ME(iccm_clken_eff[i]),
                                     .WE(iccm_wren_eff[i]),
                                     .ADR(iccm_addr_eff[i]),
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
                                     .ME(iccm_clken_eff[i]),
                                     .WE(iccm_wren_eff[i]),
                                     .ADR(iccm_addr_eff[i]),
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
                                     .ME(iccm_clken_eff[i]),
                                     .WE(iccm_wren_eff[i]),
                                     .ADR(iccm_addr_eff[i]),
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
                                     .ME(iccm_clken_eff[i]),
                                     .WE(iccm_wren_eff[i]),
                                     .ADR(iccm_addr_eff[i]),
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
                                     .ME(iccm_clken_eff[i]),
                                     .WE(iccm_wren_eff[i]),
                                     .ADR(iccm_addr_eff[i]),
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
                                     .ME(iccm_clken_eff[i]),
                                     .WE(iccm_wren_eff[i]),
                                     .ADR(iccm_addr_eff[i]),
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
                                     .ME(iccm_clken_eff[i]),
                                     .WE(iccm_wren_eff[i]),
                                     .ADR(iccm_addr_eff[i]),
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
                                     .ME(iccm_clken_eff[i]),
                                     .WE(iccm_wren_eff[i]),
                                     .ADR(iccm_addr_eff[i]),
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
  assign jtag_tck = 1'b0;
  assign jtag_tms = 1'b0;
  assign jtag_tdi = 1'b0;
  assign jtag_trst_n = 1'b0;
`endif


endmodule

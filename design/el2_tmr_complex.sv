// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Antmicro <www.antmicro.com>

`ifdef RV_TRIPLE_MODULAR_REDUNDANCY_ENABLE
module el2_tmr_complex
  import el2_pkg::*;
  import el2_mubi_pkg::*;
#(
    `include "el2_param.vh"
) (
    input logic                  clk,
    input logic                  rst_l,
    input logic                  dbg_rst_l,
    // rst_vec is supposed to be connected to a constant in the top level
    /*pragma coverage off*/
    input logic [31:1]           rst_vec,
    /*pragma coverage on*/
    input logic                  nmi_int,
    // nmi_vec is supposed to be connected to a constant in the top level
    /*pragma coverage off*/
    input logic [31:1]           nmi_vec,
    /*pragma coverage on*/
    output logic                 core_rst_l,   // This is "rst_l & dbg_core_rst_l"

    output logic                 active_l2clk,
    output logic                 free_l2clk,

    output logic [31:0] trace_rv_i_insn_ip,
    output logic [31:0] trace_rv_i_address_ip,
    output logic        trace_rv_i_valid_ip,
    output logic        trace_rv_i_exception_ip,
    output logic [4:0]  trace_rv_i_ecause_ip,
    output logic        trace_rv_i_interrupt_ip,
    output logic [31:0] trace_rv_i_tval_ip,

    // external halt/run interface
    input logic  i_cpu_halt_req,    // Asynchronous Halt request to CPU
    input logic  i_cpu_run_req,     // Asynchronous Restart request to CPU
    output logic o_cpu_halt_ack,    // Core Acknowledge to Halt request
    output logic o_cpu_halt_status, // 1'b1 indicates processor is halted
    output logic o_cpu_run_ack,     // Core Acknowledge to run request
    output logic o_debug_mode_status, // Core to the PMU that core is in debug mode. When core is in debug mode, the PMU should refrain from sendng a halt or run request

    /*pragma coverage off*/
    input logic [31:4] core_id, // CORE ID
    /*pragma coverage on*/

    // Memory Export Interface
    el2_mem_if.veer_sram_src   mem_export,
    el2_mem_if.veer_icache_src icache_export,

    // external MPC halt/run interface
    input logic mpc_debug_halt_req, // Async halt request
    input logic mpc_debug_run_req, // Async run request
    input logic mpc_reset_run_req, // Run/halt after reset
    output logic mpc_debug_halt_ack, // Halt ack
    output logic mpc_debug_run_ack, // Run ack
    output logic debug_brkpt_status, // debug breakpoint

    output logic dec_tlu_perfcnt0, // toggles when slot0 perf counter 0 has an event inc
    output logic dec_tlu_perfcnt1,
    output logic dec_tlu_perfcnt2,
    output logic dec_tlu_perfcnt3,

    //-------------------------- LSU AXI signals--------------------------
    // AXI Write Channels
    output logic                            lsu_axi_awvalid,
    input  logic                            lsu_axi_awready,
    output logic [pt.LSU_BUS_TAG-1:0]       lsu_axi_awid,
    output logic [31:0]                     lsu_axi_awaddr,
    output logic [3:0]                      lsu_axi_awregion,
    /* exclude signals that are tied to constant value in el2_lsu_bus_buffer.sv */
    /*pragma coverage off*/
    output logic [7:0]                      lsu_axi_awlen,
    /*pragma coverage on*/
    output logic [2:0]                      lsu_axi_awsize,
    /* exclude signals that are tied to constant value in el2_lsu_bus_buffer.sv */
    /*pragma coverage off*/
    output logic [1:0]                      lsu_axi_awburst,
    output logic                            lsu_axi_awlock,
    /*pragma coverage on*/
    output logic [3:0]                      lsu_axi_awcache,
    /* exclude signals that are tied to constant value in el2_lsu_bus_buffer.sv */
    /*pragma coverage off*/
    output logic [2:0]                      lsu_axi_awprot,
    output logic [3:0]                      lsu_axi_awqos,
    /*pragma coverage on*/

    output logic                            lsu_axi_wvalid,
    input  logic                            lsu_axi_wready,
    output logic [63:0]                     lsu_axi_wdata,
    output logic [7:0]                      lsu_axi_wstrb,
    output logic                            lsu_axi_wlast,

    input  logic                            lsu_axi_bvalid,
    /* exclude signals that are tied to constant value in el2_lsu_bus_buffer.sv */
    /*pragma coverage off*/
    output logic                            lsu_axi_bready,
    /*pragma coverage on*/
    input  logic [1:0]                      lsu_axi_bresp,
    input  logic [pt.LSU_BUS_TAG-1:0]       lsu_axi_bid,

    // AXI Read Channels
    output logic                            lsu_axi_arvalid,
    input  logic                            lsu_axi_arready,
    output logic [pt.LSU_BUS_TAG-1:0]       lsu_axi_arid,
    output logic [31:0]                     lsu_axi_araddr,
    output logic [3:0]                      lsu_axi_arregion,
    /* exclude signals that are tied to constant value in el2_lsu_bus_buffer.sv */
    /*pragma coverage off*/
    output logic [7:0]                      lsu_axi_arlen,
    /*pragma coverage on*/
    output logic [2:0]                      lsu_axi_arsize,
    /* exclude signals that are tied to constant value in el2_lsu_bus_buffer.sv */
    /*pragma coverage off*/
    output logic [1:0]                      lsu_axi_arburst,
    output logic                            lsu_axi_arlock,
    /*pragma coverage on*/
    output logic [3:0]                      lsu_axi_arcache,
    /* exclude signals that are tied to constant value in el2_lsu_bus_buffer.sv */
    /*pragma coverage off*/
    output logic [2:0]                      lsu_axi_arprot,
    output logic [3:0]                      lsu_axi_arqos,
    /*pragma coverage on*/

    input  logic                            lsu_axi_rvalid,
    /* exclude signals that are tied to constant value in el2_lsu_bus_buffer.sv */
    /*pragma coverage off*/
    output logic                            lsu_axi_rready,
    /*pragma coverage on*/
    input  logic [pt.LSU_BUS_TAG-1:0]       lsu_axi_rid,
    input  logic [63:0]                     lsu_axi_rdata,
    input  logic [1:0]                      lsu_axi_rresp,
    input  logic                            lsu_axi_rlast,

    //-------------------------- IFU AXI signals--------------------------
    // AXI Write Channels
    /* exclude signals that are tied to constant value in el2_ifu_mem_ctl.sv
       IFU does not use AXI write channel */
    /*pragma coverage off*/
    output logic                            ifu_axi_awvalid,
    input  logic                            ifu_axi_awready,
    output logic [pt.IFU_BUS_TAG-1:0]       ifu_axi_awid,
    output logic [31:0]                     ifu_axi_awaddr,
    output logic [3:0]                      ifu_axi_awregion,
    output logic [7:0]                      ifu_axi_awlen,
    output logic [2:0]                      ifu_axi_awsize,
    output logic [1:0]                      ifu_axi_awburst,
    output logic                            ifu_axi_awlock,
    output logic [3:0]                      ifu_axi_awcache,
    output logic [2:0]                      ifu_axi_awprot,
    output logic [3:0]                      ifu_axi_awqos,

    output logic                            ifu_axi_wvalid,
    input  logic                            ifu_axi_wready,
    output logic [63:0]                     ifu_axi_wdata,
    output logic [7:0]                      ifu_axi_wstrb,
    output logic                            ifu_axi_wlast,

    input  logic                            ifu_axi_bvalid,
    output logic                            ifu_axi_bready,
    input  logic [1:0]                      ifu_axi_bresp,
    input  logic [pt.IFU_BUS_TAG-1:0]       ifu_axi_bid,
    /*pragma coverage on*/

    // AXI Read Channels
    output logic                            ifu_axi_arvalid,
    input  logic                            ifu_axi_arready,
    output logic [pt.IFU_BUS_TAG-1:0]       ifu_axi_arid,
    output logic [31:0]                     ifu_axi_araddr,
    output logic [3:0]                      ifu_axi_arregion,
    /* exclude signals that are tied to constant value in el2_ifu_mem_ctl.sv */
    /*pragma coverage off*/
    output logic [7:0]                      ifu_axi_arlen,
    output logic [2:0]                      ifu_axi_arsize,
    output logic [1:0]                      ifu_axi_arburst,
    output logic                            ifu_axi_arlock,
    output logic [3:0]                      ifu_axi_arcache,
    output logic [2:0]                      ifu_axi_arprot,
    output logic [3:0]                      ifu_axi_arqos,
    /*pragma coverage on*/

    input  logic                            ifu_axi_rvalid,
    /* exclude signals that are tied to constant value in el2_ifu_mem_ctl.sv */
    /*pragma coverage off*/
    output logic                            ifu_axi_rready,
    /*pragma coverage on*/
    input  logic [pt.IFU_BUS_TAG-1:0]       ifu_axi_rid,
    input  logic [63:0]                     ifu_axi_rdata,
    input  logic [1:0]                      ifu_axi_rresp,
    input  logic                            ifu_axi_rlast,

    //-------------------------- SB AXI signals--------------------------
    // AXI Write Channels
    output logic                            sb_axi_awvalid,
    input  logic                            sb_axi_awready,
    /* exclude signals that are tied to constant value in dbg/el2_dbg.sv */
    /*pragma coverage off*/
    output logic [pt.SB_BUS_TAG-1:0]        sb_axi_awid,
    /*pragma coverage on*/
    output logic [31:0]                     sb_axi_awaddr,
    output logic [3:0]                      sb_axi_awregion,
    /* exclude signals that are tied to constant value in dbg/el2_dbg.sv */
    /*pragma coverage off*/
    output logic [7:0]                      sb_axi_awlen,
    /*pragma coverage on*/
    output logic [2:0]                      sb_axi_awsize,
    /* exclude signals that are tied to constant value in dbg/el2_dbg.sv */
    /*pragma coverage off*/
    output logic [1:0]                      sb_axi_awburst,
    output logic                            sb_axi_awlock,
    output logic [3:0]                      sb_axi_awcache,
    output logic [2:0]                      sb_axi_awprot,
    output logic [3:0]                      sb_axi_awqos,
    /*pragma coverage on*/

    output logic                            sb_axi_wvalid,
    input  logic                            sb_axi_wready,
    output logic [63:0]                     sb_axi_wdata,
    output logic [7:0]                      sb_axi_wstrb,
    output logic                            sb_axi_wlast,

    input  logic                            sb_axi_bvalid,
    output logic                            sb_axi_bready,
    input  logic [1:0]                      sb_axi_bresp,
    input  logic [pt.SB_BUS_TAG-1:0]        sb_axi_bid,

    // AXI Read Channels
    output logic                            sb_axi_arvalid,
    input  logic                            sb_axi_arready,
    /* exclude signals that are tied to constant value in dbg/el2_dbg.sv */
    /*pragma coverage off*/
    output logic [pt.SB_BUS_TAG-1:0]        sb_axi_arid,
    /*pragma coverage on*/
    output logic [31:0]                     sb_axi_araddr,
    output logic [3:0]                      sb_axi_arregion,
    /* exclude signals that are tied to constant value in dbg/el2_dbg.sv */
    /*pragma coverage off*/
    output logic [7:0]                      sb_axi_arlen,
    /*pragma coverage on*/
    output logic [2:0]                      sb_axi_arsize,
    /* exclude signals that are tied to constant value in dbg/el2_dbg.sv */
    /*pragma coverage off*/
    output logic [1:0]                      sb_axi_arburst,
    output logic                            sb_axi_arlock,
    output logic [3:0]                      sb_axi_arcache,
    output logic [2:0]                      sb_axi_arprot,
    output logic [3:0]                      sb_axi_arqos,
    /*pragma coverage on*/

    input  logic                            sb_axi_rvalid,
    /* exclude signals that are tied to constant value in dbg/el2_dbg.sv */
    /*pragma coverage off*/
    output logic                            sb_axi_rready,
    /*pragma coverage on*/
    input  logic [pt.SB_BUS_TAG-1:0]        sb_axi_rid,
    input  logic [63:0]                     sb_axi_rdata,
    input  logic [1:0]                      sb_axi_rresp,
    input  logic                            sb_axi_rlast,

    //-------------------------- DMA AXI signals--------------------------
    // AXI Write Channels
    input  logic                         dma_axi_awvalid,
    output logic                         dma_axi_awready,
    input  logic [pt.DMA_BUS_TAG-1:0]    dma_axi_awid,
    input  logic [31:0]                  dma_axi_awaddr,
    input  logic [2:0]                   dma_axi_awsize,
    input  logic [2:0]                   dma_axi_awprot,
    input  logic [7:0]                   dma_axi_awlen,
    input  logic [1:0]                   dma_axi_awburst,


    input  logic                         dma_axi_wvalid,
    output logic                         dma_axi_wready,
    input  logic [63:0]                  dma_axi_wdata,
    input  logic [7:0]                   dma_axi_wstrb,
    input  logic                         dma_axi_wlast,

    output logic                         dma_axi_bvalid,
    input  logic                         dma_axi_bready,
    output logic [1:0]                   dma_axi_bresp,
    output logic [pt.DMA_BUS_TAG-1:0]    dma_axi_bid,

    // AXI Read Channels
    input  logic                         dma_axi_arvalid,
    output logic                         dma_axi_arready,
    input  logic [pt.DMA_BUS_TAG-1:0]    dma_axi_arid,
    input  logic [31:0]                  dma_axi_araddr,
    input  logic [2:0]                   dma_axi_arsize,
    input  logic [2:0]                   dma_axi_arprot,
    input  logic [7:0]                   dma_axi_arlen,
    input  logic [1:0]                   dma_axi_arburst,

    output logic                         dma_axi_rvalid,
    input  logic                         dma_axi_rready,
    output logic [pt.DMA_BUS_TAG-1:0]    dma_axi_rid,
    output logic [63:0]                  dma_axi_rdata,
    output logic [1:0]                   dma_axi_rresp,
    output logic                         dma_axi_rlast,


  //// AHB LITE BUS
    output logic [31:0] haddr,
    /* exclude signals that are tied to constant value in axi4_to_ahb.sv */
    /*pragma coverage off*/
    output logic [2:0]  hburst,
    output logic        hmastlock,
    /*pragma coverage on*/
    output logic [3:0]  hprot,
    output logic [2:0]  hsize,
    output logic [1:0]  htrans,
    output logic        hwrite,

    input  logic [63:0] hrdata,
    input  logic        hready,
    input  logic        hresp,

    // LSU AHB Master
    output logic [31:0] lsu_haddr,
    /* exclude signals that are tied to constant value in axi4_to_ahb.sv */
    /*pragma coverage off*/
    output logic [2:0]  lsu_hburst,
    output logic        lsu_hmastlock,
    /*pragma coverage on*/
    output logic [3:0]  lsu_hprot,
    output logic [2:0]  lsu_hsize,
    output logic [1:0]  lsu_htrans,
    output logic        lsu_hwrite,
    output logic [63:0] lsu_hwdata,

    input  logic [63:0] lsu_hrdata,
    input  logic        lsu_hready,
    input  logic        lsu_hresp,

    //System Bus Debug Master
    output logic [31:0] sb_haddr,
    /* exclude signals that are tied to constant value in axi4_to_ahb.sv */
    /*pragma coverage off*/
    output logic [2:0]  sb_hburst,
    output logic        sb_hmastlock,
    /*pragma coverage on*/
    output logic [3:0]  sb_hprot,
    output logic [2:0]  sb_hsize,
    output logic [1:0]  sb_htrans,
    output logic        sb_hwrite,
    output logic [63:0] sb_hwdata,

    input  logic [63:0] sb_hrdata,
    input  logic        sb_hready,
    input  logic        sb_hresp,

    // DMA Slave
    input  logic        dma_hsel,
    input  logic [31:0] dma_haddr,
    input  logic [2:0]  dma_hburst,
    input  logic        dma_hmastlock,
    input  logic [3:0]  dma_hprot,
    input  logic [2:0]  dma_hsize,
    input  logic [1:0]  dma_htrans,
    input  logic        dma_hwrite,
    input  logic [63:0] dma_hwdata,
    input  logic        dma_hreadyin,

    output logic [63:0] dma_hrdata,
    output logic        dma_hreadyout,
    output logic        dma_hresp,

    input  logic        lsu_bus_clk_en,
    input  logic        ifu_bus_clk_en,
    input  logic        dbg_bus_clk_en,
    input  logic        dma_bus_clk_en,

    input  logic        dmi_reg_en,                // read or write
    input  logic [6:0]  dmi_reg_addr,              // address of DM register
    input  logic        dmi_reg_wr_en,             // write instruction
    input  logic [31:0] dmi_reg_wdata,             // write data
    output logic [31:0] dmi_reg_rdata,

    // Boot configuration
    input  el2_mubi_pkg::el2_mubi_t core_active_0,
    input  el2_mubi_pkg::el2_mubi_t core_active_1,
    input  el2_mubi_pkg::el2_mubi_t core_active_2,

    // ICCM/DCCM ECC status
    output logic                 iccm_ecc_single_error,
    output logic                 iccm_ecc_double_error,
    output logic                 dccm_ecc_single_error,
    output logic                 dccm_ecc_double_error,
    output logic                 dccm_write_readback_error,

    input logic [pt.PIC_TOTAL_INT:1]           extintsrc_req,
    input logic                   timer_int,
    input logic                   soft_int,

    // A fatal, unrecoverable fault has been detected. Once asserted it can only
    // be cleared by a hard reset via rst_l
    output el2_mubi_pkg::el2_mubi_t tmr_fatal,
    // Initiate the recovery sequence manually
    input el2_mubi_pkg::el2_mubi_t tmr_recovery_init,
    // A recoverable error has been detected and the recovery procedure is pending
    output el2_mubi_pkg::el2_mubi_t tmr_recovery_pending,
    // The recovery procedure has failed. Once asserted it can only be cleared
    // by a hard reset via rst_l
    output el2_mubi_pkg::el2_mubi_t tmr_recovery_fault,
    // Individual core fault status
    output el2_mubi_pkg::el2_mubi_t tmr_core_fault[3],

    // Excluding scan_mode from coverage as its usage is determined by the integrator of the VeeR core.
    /*pragma coverage off*/
    input logic                   scan_mode
    /*pragma coverage on*/
);

  // Cores Buses
  logic        clk_veer[3];
  logic        sync_rst_l;
  logic        sync_rst_l_veer[3];
  logic        core_rst_l_veer[3];
  logic [31:1] rst_vec_veer[3];
  logic        nmi_int_veer[3];
  logic [31:1] nmi_vec_veer[3];
  logic        active_state_veer[3];
  logic        active_l2clk_veer[3];
  logic        free_l2clk_veer[3];
  logic        timer_int_veer[3];
  logic        soft_int_veer[3];
  logic        lsu_idle_any_veer[3];

  logic [31:0] trace_rv_i_insn_ip_veer[3];
  logic [31:0] trace_rv_i_address_ip_veer[3];
  logic        trace_rv_i_valid_ip_veer[3];
  logic        trace_rv_i_exception_ip_veer[3];
  logic [4:0]  trace_rv_i_ecause_ip_veer[3];
  logic        trace_rv_i_interrupt_ip_veer[3];
  logic [31:0] trace_rv_i_tval_ip_veer[3];


  logic dccm_clk_override_veer[3];
  logic icm_clk_override_veer[3];
  logic dec_tlu_bus_clk_override_veer[3];
  logic dec_tlu_force_halt_veer[3];
  logic dec_tlu_core_ecc_disable_veer[3];
  logic dec_tlu_dec_clk_override_veer[3];

  // Core ctrl signals between CPU and Recovery
  logic i_cpu_halt_req_veer[3];
  logic o_cpu_halt_ack_veer[3];
  logic i_cpu_run_req_veer[3];
  logic o_cpu_run_ack_veer[3];
  logic o_cpu_halt_status_veer[3];
  logic o_debug_mode_status_veer[3];

  // Core ctrl signals betwen Recovery and external
  logic ext_mpc_debug_halt_req_veer[3];
  logic ext_mpc_debug_halt_ack_veer[3];
  logic ext_mpc_debug_run_req_veer[3];
  logic ext_mpc_debug_run_ack_veer[3];
  logic ext_mpc_reset_run_req_veer[3];

  // external MPC halt/run interface
  logic mpc_debug_halt_req_veer[3];
  logic mpc_debug_halt_ack_veer[3];
  logic mpc_debug_run_req_veer[3];
  logic mpc_debug_run_ack_veer[3];
  logic mpc_reset_run_req_veer[3];

  logic debug_brkpt_status_veer[3];

  // Program counter
  logic [31:1] dec_tlu_npc_veer[3];

  // Internal timers
  logic        dec_csr_wen_r_mod_veer[3];
  logic [11:0] dec_csr_wraddr_r_veer[3];
  logic [31:0] dec_csr_wrdata_r_veer[3];
  logic        csr_mitctl0_veer[3];
  logic        csr_mitctl1_veer[3];
  logic        csr_mitb0_veer[3];
  logic        csr_mitb1_veer[3];
  logic        csr_mitcnt0_veer[3];
  logic        csr_mitcnt1_veer[3];
  logic        dec_pause_state_veer[3];
  logic        dec_tlu_pmu_fw_halted_veer[3];
  logic        internal_dbg_halt_timers_veer[3];
  logic [31:0] dec_timer_rddata_d_veer[3];
  logic        dec_timer_read_d_veer[3];
  logic        dec_timer_t0_pulse_veer[3];
  logic        dec_timer_t1_pulse_veer[3];

  // PIC registers
  logic        pic_clk_override_veer[3];
  logic        pic_io_clk_override_veer[3];
  logic        picm_wren_veer[3];
  logic        picm_rden_veer[3];
  logic        picm_mken_veer[3];
  logic [31:0] picm_rdaddr_veer[3];
  logic [31:0] picm_wraddr_veer[3];
  logic [31:0] picm_wr_data_veer[3];
  logic [31:0] picm_rd_data_veer[3];
  logic [7:0]  pic_claimid_veer[3];
  logic [3:0]  pic_pl_veer[3], meicurpl_veer[3], meipt_veer[3];
  logic        mexintpend_veer[3];
  logic        mhwakeup_veer[3];

  // Perf registers
  logic dec_tlu_perfcnt0_veer[3];
  logic dec_tlu_perfcnt1_veer[3];
  logic dec_tlu_perfcnt2_veer[3];
  logic dec_tlu_perfcnt3_veer[3];
  // DCCM
  logic                           dccm_wren_veer[3];
  logic                           dccm_rden_veer[3];
  logic [pt.DCCM_BITS-1:0]        dccm_wr_addr_lo_veer[3];
  logic [pt.DCCM_BITS-1:0]        dccm_wr_addr_hi_veer[3];
  logic [pt.DCCM_BITS-1:0]        dccm_rd_addr_lo_veer[3];
  logic [pt.DCCM_BITS-1:0]        dccm_rd_addr_hi_veer[3];
  logic [pt.DCCM_FDATA_WIDTH-1:0] dccm_wr_data_lo_veer[3];
  logic [pt.DCCM_FDATA_WIDTH-1:0] dccm_wr_data_hi_veer[3];
  logic [pt.DCCM_FDATA_WIDTH-1:0] dccm_rd_data_lo_veer[3];
  logic [pt.DCCM_FDATA_WIDTH-1:0] dccm_rd_data_hi_veer[3];
  logic                           dccm_write_readback_error_veer[3];

  // ICCM
  logic [pt.ICCM_BITS-1:1] iccm_rw_addr_veer[3];
  logic                    iccm_wren_veer[3];
  logic                    iccm_rden_veer[3];
  logic [2:0]              iccm_wr_size_veer[3];
  logic [77:0]             iccm_wr_data_veer[3];
  logic                    iccm_buf_correct_ecc_veer[3];
  logic                    iccm_correction_state_veer[3];
  logic [77:0]             iccm_rd_data_ecc_veer[3];

  // ICACHE
  logic [31:1]                          ic_rw_addr_veer[3];
  logic [pt.ICACHE_NUM_WAYS-1:0]        ic_tag_valid_veer[3];
  logic [pt.ICACHE_NUM_WAYS-1:0]        ic_wr_en_veer[3];
  logic                                 ic_rd_en_veer[3];

  logic [pt.ICACHE_BANKS_WAY-1:0][70:0] ic_wr_data_veer[3];
  logic [141:0]                         ic_rd_data_veer[3];
  logic [70:0]                          ic_debug_rd_data_veer[3];
  logic [25:0]                          ictag_debug_rd_data_veer[3];
  logic [70:0]                          ic_debug_wr_data_veer[3];

  logic [pt.ICACHE_INDEX_HI:3]          ic_debug_addr_veer[3];
  logic                                 ic_debug_rd_en_veer[3];
  logic                                 ic_debug_wr_en_veer[3];
  logic                                 ic_debug_tag_array_veer[3];
  logic [pt.ICACHE_NUM_WAYS-1:0]        ic_debug_way_veer[3];

  logic [pt.ICACHE_NUM_WAYS-1:0]        ic_rd_hit_veer[3];
  logic                                 ic_tag_perr_veer[3];

  //-------------------------- LSU AXI signals--------------------------
  // AXI Write Channels
  logic                      lsu_axi_awvalid_veer[3];
  logic                      lsu_axi_awready_veer[3];
  logic [pt.LSU_BUS_TAG-1:0] lsu_axi_awid_veer[3];
  logic [31:0]               lsu_axi_awaddr_veer[3];
  logic [3:0]                lsu_axi_awregion_veer[3];
  logic [7:0]                lsu_axi_awlen_veer[3];
  logic [2:0]                lsu_axi_awsize_veer[3];
  logic [1:0]                lsu_axi_awburst_veer[3];
  logic                      lsu_axi_awlock_veer[3];
  logic [3:0]                lsu_axi_awcache_veer[3];
  logic [2:0]                lsu_axi_awprot_veer[3];
  logic [3:0]                lsu_axi_awqos_veer[3];
  logic                      lsu_axi_wvalid_veer[3];
  logic                      lsu_axi_wready_veer[3];
  logic [63:0]               lsu_axi_wdata_veer[3];
  logic [7:0]                lsu_axi_wstrb_veer[3];
  logic                      lsu_axi_wlast_veer[3];
  logic                      lsu_axi_bvalid_veer[3];
  logic                      lsu_axi_bready_veer[3];
  logic [1:0]                lsu_axi_bresp_veer[3];
  logic [pt.LSU_BUS_TAG-1:0] lsu_axi_bid_veer[3];

  // AXI Read Channels
  logic                      lsu_axi_arvalid_veer[3];
  logic                      lsu_axi_arready_veer[3];
  logic [pt.LSU_BUS_TAG-1:0] lsu_axi_arid_veer[3];
  logic [31:0]               lsu_axi_araddr_veer[3];
  logic [3:0]                lsu_axi_arregion_veer[3];
  logic [7:0]                lsu_axi_arlen_veer[3];
  logic [2:0]                lsu_axi_arsize_veer[3];
  logic [1:0]                lsu_axi_arburst_veer[3];
  logic                      lsu_axi_arlock_veer[3];
  logic [3:0]                lsu_axi_arcache_veer[3];
  logic [2:0]                lsu_axi_arprot_veer[3];
  logic [3:0]                lsu_axi_arqos_veer[3];
  logic                      lsu_axi_rvalid_veer[3];
  logic                      lsu_axi_rready_veer[3];
  logic [pt.LSU_BUS_TAG-1:0] lsu_axi_rid_veer[3];
  logic [63:0]               lsu_axi_rdata_veer[3];
  logic [1:0]                lsu_axi_rresp_veer[3];
  logic                      lsu_axi_rlast_veer[3];

  //-------------------------- IFU AXI signals--------------------------
  // AXI Write Channels
  logic                      ifu_axi_awvalid_veer[3];
  logic                      ifu_axi_awready_veer[3];
  logic [pt.IFU_BUS_TAG-1:0] ifu_axi_awid_veer[3];
  logic [31:0]               ifu_axi_awaddr_veer[3];
  logic [3:0]                ifu_axi_awregion_veer[3];
  logic [7:0]                ifu_axi_awlen_veer[3];
  logic [2:0]                ifu_axi_awsize_veer[3];
  logic [1:0]                ifu_axi_awburst_veer[3];
  logic                      ifu_axi_awlock_veer[3];
  logic [3:0]                ifu_axi_awcache_veer[3];
  logic [2:0]                ifu_axi_awprot_veer[3];
  logic [3:0]                ifu_axi_awqos_veer[3];
  logic                      ifu_axi_wvalid_veer[3];
  logic                      ifu_axi_wready_veer[3];
  logic [63:0]               ifu_axi_wdata_veer[3];
  logic [7:0]                ifu_axi_wstrb_veer[3];
  logic                      ifu_axi_wlast_veer[3];
  logic                      ifu_axi_bvalid_veer[3];
  logic                      ifu_axi_bready_veer[3];
  logic [1:0]                ifu_axi_bresp_veer[3];
  logic [pt.IFU_BUS_TAG-1:0] ifu_axi_bid_veer[3];

  // AXI Read Channels
  logic                      ifu_axi_arvalid_veer[3];
  logic                      ifu_axi_arready_veer[3];
  logic [pt.IFU_BUS_TAG-1:0] ifu_axi_arid_veer[3];
  logic [31:0]               ifu_axi_araddr_veer[3];
  logic [3:0]                ifu_axi_arregion_veer[3];
  logic [7:0]                ifu_axi_arlen_veer[3];
  logic [2:0]                ifu_axi_arsize_veer[3];
  logic [1:0]                ifu_axi_arburst_veer[3];
  logic                      ifu_axi_arlock_veer[3];
  logic [3:0]                ifu_axi_arcache_veer[3];
  logic [2:0]                ifu_axi_arprot_veer[3];
  logic [3:0]                ifu_axi_arqos_veer[3];
  logic                      ifu_axi_rvalid_veer[3];
  logic                      ifu_axi_rready_veer[3];
  logic [pt.IFU_BUS_TAG-1:0] ifu_axi_rid_veer[3];
  logic [63:0]               ifu_axi_rdata_veer[3];
  logic [1:0]                ifu_axi_rresp_veer[3];
  logic                      ifu_axi_rlast_veer[3];

  //-------------------------- SB AXI signals--------------------------
  // AXI Write Channels
  logic                     sb_axi_awvalid_veer[3];
  logic                     sb_axi_awready_veer[3];
  logic [pt.SB_BUS_TAG-1:0] sb_axi_awid_veer[3];
  logic [31:0]              sb_axi_awaddr_veer[3];
  logic [3:0]               sb_axi_awregion_veer[3];
  logic [7:0]               sb_axi_awlen_veer[3];
  logic [2:0]               sb_axi_awsize_veer[3];
  logic [1:0]               sb_axi_awburst_veer[3];
  logic                     sb_axi_awlock_veer[3];
  logic [3:0]               sb_axi_awcache_veer[3];
  logic [2:0]               sb_axi_awprot_veer[3];
  logic [3:0]               sb_axi_awqos_veer[3];
  logic                     sb_axi_wvalid_veer[3];
  logic                     sb_axi_wready_veer[3];
  logic [63:0]              sb_axi_wdata_veer[3];
  logic [7:0]               sb_axi_wstrb_veer[3];
  logic                     sb_axi_wlast_veer[3];
  logic                     sb_axi_bvalid_veer[3];
  logic                     sb_axi_bready_veer[3];
  logic [1:0]               sb_axi_bresp_veer[3];
  logic [pt.SB_BUS_TAG-1:0] sb_axi_bid_veer[3];

  // AXI Read Channels
  logic                     sb_axi_arvalid_veer[3];
  logic                     sb_axi_arready_veer[3];
  logic [pt.SB_BUS_TAG-1:0] sb_axi_arid_veer[3];
  logic [31:0]              sb_axi_araddr_veer[3];
  logic [3:0]               sb_axi_arregion_veer[3];
  logic [7:0]               sb_axi_arlen_veer[3];
  logic [2:0]               sb_axi_arsize_veer[3];
  logic [1:0]               sb_axi_arburst_veer[3];
  logic                     sb_axi_arlock_veer[3];
  logic [3:0]               sb_axi_arcache_veer[3];
  logic [2:0]               sb_axi_arprot_veer[3];
  logic [3:0]               sb_axi_arqos_veer[3];
  logic                     sb_axi_rvalid_veer[3];
  logic                     sb_axi_rready_veer[3];
  logic [pt.SB_BUS_TAG-1:0] sb_axi_rid_veer[3];
  logic [63:0]              sb_axi_rdata_veer[3];
  logic [1:0]               sb_axi_rresp_veer[3];
  logic                     sb_axi_rlast_veer[3];

  //-------------------------- DMA AXI signals--------------------------
  // AXI Write Channels
  logic                      dma_axi_awvalid_veer[3];
  logic                      dma_axi_awready_veer[3];
  logic [pt.DMA_BUS_TAG-1:0] dma_axi_awid_veer[3];
  logic [31:0]               dma_axi_awaddr_veer[3];
  logic [2:0]                dma_axi_awsize_veer[3];
  logic [2:0]                dma_axi_awprot_veer[3];
  logic [7:0]                dma_axi_awlen_veer[3];
  logic [1:0]                dma_axi_awburst_veer[3];
  logic                      dma_axi_wvalid_veer[3];
  logic                      dma_axi_wready_veer[3];
  logic [63:0]               dma_axi_wdata_veer[3];
  logic [7:0]                dma_axi_wstrb_veer[3];
  logic                      dma_axi_wlast_veer[3];
  logic                      dma_axi_bvalid_veer[3];
  logic                      dma_axi_bready_veer[3];
  logic [1:0]                dma_axi_bresp_veer[3];
  logic [pt.DMA_BUS_TAG-1:0] dma_axi_bid_veer[3];

  // AXI Read Channels
  logic                      dma_axi_arvalid_veer[3];
  logic                      dma_axi_arready_veer[3];
  logic [pt.DMA_BUS_TAG-1:0] dma_axi_arid_veer[3];
  logic [31:0]               dma_axi_araddr_veer[3];
  logic [2:0]                dma_axi_arsize_veer[3];
  logic [2:0]                dma_axi_arprot_veer[3];
  logic [7:0]                dma_axi_arlen_veer[3];
  logic [1:0]                dma_axi_arburst_veer[3];
  logic                      dma_axi_rvalid_veer[3];
  logic                      dma_axi_rready_veer[3];
  logic [pt.DMA_BUS_TAG-1:0] dma_axi_rid_veer[3];
  logic [63:0]               dma_axi_rdata_veer[3];
  logic [1:0]                dma_axi_rresp_veer[3];
  logic                      dma_axi_rlast_veer[3];

  logic        dmi_reg_en_veer[3];                // read or write
  logic [6:0]  dmi_reg_addr_veer[3];              // address of DM register
  logic        dmi_reg_wr_en_veer[3];             // write instruction
  logic [31:0] dmi_reg_wdata_veer[3];             // write data
  logic [31:0] dmi_reg_rdata_veer[3];

  // ICCM/DCCM ECC status
  logic iccm_ecc_single_error_veer[3];
  logic iccm_ecc_double_error_veer[3];
  logic dccm_ecc_single_error_veer[3];
  logic dccm_ecc_double_error_veer[3];

  // GPR recovery signals
  el2_mubi_pkg::el2_mubi_t recovery_gpr_en_veer[3];
  logic                    recovery_gpr_wen_veer[3];
  logic [ 4:0]             recovery_gpr_wraddr_veer[3];
  logic [31:0]             recovery_gpr_wrdata_veer[3];
  logic [ 4:0]             recovery_gpr_rdaddr_veer[3];
  logic [31:0]             recovery_gpr_rddata_veer[3];

  // CSR recovery signals
  el2_mubi_pkg::el2_mubi_t recovery_csr_en_veer[3];
  logic                    recovery_csr_wen_veer[3];
  logic [11:0]             recovery_csr_wraddr_veer[3];
  logic [31:0]             recovery_csr_wrdata_veer[3];
  logic [11:0]             recovery_csr_rdaddr_veer[3];
  logic [31:0]             recovery_csr_rddata_veer[3];

  // MCPC recovery signals
  logic [31:0] recovery_pause_rddata_veer[3];
  logic        recovery_pause_state_rddata_veer[3];
  logic        recovery_pause_write_veer[3];
  logic [31:0] recovery_pause_wrdata_veer[3];
  logic        recovery_pause_state_wrdata_veer[3];

  // Privilege mode recovery signals
  logic        recovery_priv_mode_rddata_veer[3];
  logic        recovery_priv_mode_write_veer[3];
  logic        recovery_priv_mode_wrdata_veer[3];

  // VeeR <-> Memories interfaces
  el2_mem_if local_ccm_export();
  el2_mem_if mem_export_veer[3]();

  // POST TMR AXI
  //-------------------------- LSU AXI signals--------------------------
  // AXI Write Channels
  logic                      lsu_axi_awvalid_int;
  logic                      lsu_axi_awready_int;
  logic [pt.LSU_BUS_TAG-1:0] lsu_axi_awid_int;
  logic [31:0]               lsu_axi_awaddr_int;
  logic [3:0]                lsu_axi_awregion_int;
  logic [7:0]                lsu_axi_awlen_int;
  logic [2:0]                lsu_axi_awsize_int;
  logic [1:0]                lsu_axi_awburst_int;
  logic                      lsu_axi_awlock_int;
  logic [3:0]                lsu_axi_awcache_int;
  logic [2:0]                lsu_axi_awprot_int;
  logic [3:0]                lsu_axi_awqos_int;
  logic                      lsu_axi_wvalid_int;
  logic                      lsu_axi_wready_int;
  logic [63:0]               lsu_axi_wdata_int;
  logic [7:0]                lsu_axi_wstrb_int;
  logic                      lsu_axi_wlast_int;
  logic                      lsu_axi_bvalid_int;
  logic                      lsu_axi_bready_int;
  logic [1:0]                lsu_axi_bresp_int;
  logic [pt.LSU_BUS_TAG-1:0] lsu_axi_bid_int;
  // AXI Read Channels
  logic                      lsu_axi_arvalid_int;
  logic                      lsu_axi_arready_int;
  logic [pt.LSU_BUS_TAG-1:0] lsu_axi_arid_int;
  logic [31:0]               lsu_axi_araddr_int;
  logic [3:0]                lsu_axi_arregion_int;
  logic [7:0]                lsu_axi_arlen_int;
  logic [2:0]                lsu_axi_arsize_int;
  logic [1:0]                lsu_axi_arburst_int;
  logic                      lsu_axi_arlock_int;
  logic [3:0]                lsu_axi_arcache_int;
  logic [2:0]                lsu_axi_arprot_int;
  logic [3:0]                lsu_axi_arqos_int;
  logic                      lsu_axi_rvalid_int;
  logic                      lsu_axi_rready_int;
  logic [pt.LSU_BUS_TAG-1:0] lsu_axi_rid_int;
  logic [63:0]               lsu_axi_rdata_int;
  logic [1:0]                lsu_axi_rresp_int;
  logic                      lsu_axi_rlast_int;
  //-------------------------- IFU AXI signals--------------------------
  // AXI Write Channels
  logic                      ifu_axi_awvalid_int;
  logic                      ifu_axi_awready_int;
  logic [pt.IFU_BUS_TAG-1:0] ifu_axi_awid_int;
  logic [31:0]               ifu_axi_awaddr_int;
  logic [3:0]                ifu_axi_awregion_int;
  logic [7:0]                ifu_axi_awlen_int;
  logic [2:0]                ifu_axi_awsize_int;
  logic [1:0]                ifu_axi_awburst_int;
  logic                      ifu_axi_awlock_int;
  logic [3:0]                ifu_axi_awcache_int;
  logic [2:0]                ifu_axi_awprot_int;
  logic [3:0]                ifu_axi_awqos_int;
  logic                      ifu_axi_wvalid_int;
  logic                      ifu_axi_wready_int;
  logic [63:0]               ifu_axi_wdata_int;
  logic [7:0]                ifu_axi_wstrb_int;
  logic                      ifu_axi_wlast_int;
  logic                      ifu_axi_bvalid_int;
  logic                      ifu_axi_bready_int;
  logic [1:0]                ifu_axi_bresp_int;
  logic [pt.IFU_BUS_TAG-1:0] ifu_axi_bid_int;
  // AXI Read Channels
  logic                      ifu_axi_arvalid_int;
  logic                      ifu_axi_arready_int;
  logic [pt.IFU_BUS_TAG-1:0] ifu_axi_arid_int;
  logic [31:0]               ifu_axi_araddr_int;
  logic [3:0]                ifu_axi_arregion_int;
  logic [7:0]                ifu_axi_arlen_int;
  logic [2:0]                ifu_axi_arsize_int;
  logic [1:0]                ifu_axi_arburst_int;
  logic                      ifu_axi_arlock_int;
  logic [3:0]                ifu_axi_arcache_int;
  logic [2:0]                ifu_axi_arprot_int;
  logic [3:0]                ifu_axi_arqos_int;
  logic                      ifu_axi_rvalid_int;
  logic                      ifu_axi_rready_int;
  logic [pt.IFU_BUS_TAG-1:0] ifu_axi_rid_int;
  logic [63:0]               ifu_axi_rdata_int;
  logic [1:0]                ifu_axi_rresp_int;
  logic                      ifu_axi_rlast_int;
  //-------------------------- SB AXI signals--------------------------
  // AXI Write Channels
  logic                     sb_axi_awvalid_int;
  logic                     sb_axi_awready_int;
  logic [pt.SB_BUS_TAG-1:0] sb_axi_awid_int;
  logic [31:0]              sb_axi_awaddr_int;
  logic [3:0]               sb_axi_awregion_int;
  logic [7:0]               sb_axi_awlen_int;
  logic [2:0]               sb_axi_awsize_int;
  logic [1:0]               sb_axi_awburst_int;
  logic                     sb_axi_awlock_int;
  logic [3:0]               sb_axi_awcache_int;
  logic [2:0]               sb_axi_awprot_int;
  logic [3:0]               sb_axi_awqos_int;
  logic                     sb_axi_wvalid_int;
  logic                     sb_axi_wready_int;
  logic [63:0]              sb_axi_wdata_int;
  logic [7:0]               sb_axi_wstrb_int;
  logic                     sb_axi_wlast_int;
  logic                     sb_axi_bvalid_int;
  logic                     sb_axi_bready_int;
  logic [1:0]               sb_axi_bresp_int;
  logic [pt.SB_BUS_TAG-1:0] sb_axi_bid_int;
  // AXI Read Channels
  logic                     sb_axi_arvalid_int;
  logic                     sb_axi_arready_int;
  logic [pt.SB_BUS_TAG-1:0] sb_axi_arid_int;
  logic [31:0]              sb_axi_araddr_int;
  logic [3:0]               sb_axi_arregion_int;
  logic [7:0]               sb_axi_arlen_int;
  logic [2:0]               sb_axi_arsize_int;
  logic [1:0]               sb_axi_arburst_int;
  logic                     sb_axi_arlock_int;
  logic [3:0]               sb_axi_arcache_int;
  logic [2:0]               sb_axi_arprot_int;
  logic [3:0]               sb_axi_arqos_int;
  logic                     sb_axi_rvalid_int;
  logic                     sb_axi_rready_int;
  logic [pt.SB_BUS_TAG-1:0] sb_axi_rid_int;
  logic [63:0]              sb_axi_rdata_int;
  logic [1:0]               sb_axi_rresp_int;
  logic                     sb_axi_rlast_int;
  //-------------------------- DMA AXI signals--------------------------
  // AXI Write Channels
  logic                      dma_axi_awvalid_int;
  logic                      dma_axi_awready_int;
  logic [pt.DMA_BUS_TAG-1:0] dma_axi_awid_int;
  logic [31:0]               dma_axi_awaddr_int;
  logic [2:0]                dma_axi_awsize_int;
  logic [2:0]                dma_axi_awprot_int;
  logic [7:0]                dma_axi_awlen_int;
  logic [1:0]                dma_axi_awburst_int;
  logic                      dma_axi_wvalid_int;
  logic                      dma_axi_wready_int;
  logic [63:0]               dma_axi_wdata_int;
  logic [7:0]                dma_axi_wstrb_int;
  logic                      dma_axi_wlast_int;
  logic                      dma_axi_bvalid_int;
  logic                      dma_axi_bready_int;
  logic [1:0]                dma_axi_bresp_int;
  logic [pt.DMA_BUS_TAG-1:0] dma_axi_bid_int;
  // AXI Read Channels
  logic                      dma_axi_arvalid_int;
  logic                      dma_axi_arready_int;
  logic [pt.DMA_BUS_TAG-1:0] dma_axi_arid_int;
  logic [31:0]               dma_axi_araddr_int;
  logic [2:0]                dma_axi_arsize_int;
  logic [2:0]                dma_axi_arprot_int;
  logic [7:0]                dma_axi_arlen_int;
  logic [1:0]                dma_axi_arburst_int;
  logic                      dma_axi_rvalid_int;
  logic                      dma_axi_rready_int;
  logic [pt.DMA_BUS_TAG-1:0] dma_axi_rid_int;
  logic [63:0]               dma_axi_rdata_int;
  logic [1:0]                dma_axi_rresp_int;
  logic                      dma_axi_rlast_int;

  logic dec_tlu_bus_clk_override_int;
  logic dec_tlu_force_halt_int;
  el2_mubi_pkg::el2_mubi_t lsu_idle_any_int;

  logic dbg_core_rst_l_ungated[3];
  logic dbg_core_rst_l[3];
  logic dbg_core_rst_neg_l[3];
  logic dbg_core_rst_l_voted;
  el2_mubi_pkg::el2_mubi_t dbg_core_rst_l_fault[3];
  el2_mubi_pkg::el2_mubi_t dbg_core_rst_l_critical;

  // PIC ports
  logic        pic_clk_override_int;
  logic        pic_io_clk_override_int;
  logic        picm_wren_int;
  logic        picm_rden_int;
  logic        picm_mken_int;
  logic [31:0] picm_rdaddr_int;
  logic [31:0] picm_wraddr_int;
  logic [31:0] picm_wr_data_int;
  logic [31:0] picm_rd_data_int;
  logic [7:0]  pic_claimid_int;
  logic [3:0]  pic_pl_int, meicurpl_int, meipt_int;
  logic        mexintpend_int;
  logic        mhwakeup_int;

  logic        free_clk;

  //-------------------------------------------------------------------

  // TMR AXI fault signals
  el2_mubi_pkg::el2_mubi_t axi_fault_d[3];
  el2_mubi_pkg::el2_mubi_t axi_fault_q[3];
  el2_mubi_pkg::el2_mubi_t axi_fault_clr[3];

  el2_mubi_pkg::el2_mubi_t dma_axi_inhibit;
  el2_mubi_pkg::el2_mubi_t dma_axi_pending;
  el2_mubi_pkg::el2_mubi_t dma_axi_count_fatal;

  // TMR ICCM fault signals
  el2_mubi_pkg::el2_mubi_t iccm_fault_d[3];
  el2_mubi_pkg::el2_mubi_t iccm_fault_q[3];
  el2_mubi_pkg::el2_mubi_t iccm_fault_clr[3];

  // TMR DCCM fault signals
  el2_mubi_pkg::el2_mubi_t dccm_fault_d[3];
  el2_mubi_pkg::el2_mubi_t dccm_fault_q[3];
  el2_mubi_pkg::el2_mubi_t dccm_fault_clr[3];

  // TMR I-Cache fault signals
  el2_mubi_pkg::el2_mubi_t ic_fault_d[3];
  el2_mubi_pkg::el2_mubi_t ic_fault_q[3];
  el2_mubi_pkg::el2_mubi_t ic_fault_clr[3];

  // TMR PIC fault signals
  el2_mubi_pkg::el2_mubi_t pic_fault_d[3];
  el2_mubi_pkg::el2_mubi_t pic_fault_q[3];
  el2_mubi_pkg::el2_mubi_t pic_fault_clr[3];

  // TMR DMI fault signals
  el2_mubi_pkg::el2_mubi_t dmi_fault_d[3];
  el2_mubi_pkg::el2_mubi_t dmi_fault_q[3];
  el2_mubi_pkg::el2_mubi_t dmi_fault_clr[3];

  // TMR Miscellaneus fault signals
  el2_mubi_pkg::el2_mubi_t misc_fault_d[3];
  el2_mubi_pkg::el2_mubi_t misc_fault_q[3];
  el2_mubi_pkg::el2_mubi_t misc_fault_clr[3];

  // TMR exec ctrl fault signals
  el2_mubi_pkg::el2_mubi_t exec_fault_d[3];
  el2_mubi_pkg::el2_mubi_t exec_fault_q[3];
  el2_mubi_pkg::el2_mubi_t exec_fault_clr[3];

  // TMR dec timer signals
  el2_mubi_pkg::el2_mubi_t dec_timer_ctl_fault_d[3];
  el2_mubi_pkg::el2_mubi_t dec_timer_ctl_fault_q[3];
  el2_mubi_pkg::el2_mubi_t dec_timer_ctl_fault_clr[3];

  // TODO: Other fault signals

  //-------------------------------------------------------------------
  // Global TMR fault state and control
  el2_mubi_pkg::el2_mubi_t core_active[3];

  el2_mubi_pkg::el2_mubi_t tmr_fault;
  el2_mubi_pkg::el2_mubi_t recovery_fault;
  el2_mubi_pkg::el2_mubi_t recovery_fault_valid;
  assign recovery_fault_valid = mubi_invalid_to_true(recovery_fault);

  el2_mubi_pkg::el2_mubi_t tmr_fault_q[3];
  el2_mubi_pkg::el2_mubi_t tmr_fault_clr;

  // Set tmr_mode if all 3 cores are active
  el2_mubi_pkg::el2_mubi_t tmr_mode;
  assign tmr_mode = mubi_and3(core_active[0], core_active[1], core_active[2]);

  // TODO: Potentially move the following to a new "el2_tmr_fault" module
  generate for(genvar i=0; i<3; i=i+1) begin : fault
    el2_mubi_pkg::el2_mubi_t tmr_fault_d;
    el2_mubi_pkg::el2_mubi_t tmr_fault_r;
    el2_mubi_pkg::el2_mubi_t tmr_fault_r_next;

    assign axi_fault_d[i]    = tmr_fault_d;
    assign axi_fault_clr[i]  = tmr_fault_clr;

    assign iccm_fault_d[i]   = tmr_fault_d;
    assign iccm_fault_clr[i] = tmr_fault_clr;

    assign dccm_fault_d[i]   = tmr_fault_d;
    assign dccm_fault_clr[i] = tmr_fault_clr;

    assign ic_fault_d[i]     = tmr_fault_d;
    assign ic_fault_clr[i]   = tmr_fault_clr;

    assign pic_fault_d[i]    = tmr_fault_d;
    assign pic_fault_clr[i]  = tmr_fault_clr;

    assign dmi_fault_d[i]    = tmr_fault_d;
    assign dmi_fault_clr[i]  = tmr_fault_clr;

    assign misc_fault_d[i]   = tmr_fault_d;
    assign misc_fault_clr[i] = tmr_fault_clr;

    assign exec_fault_d[i]   = tmr_fault_d;
    assign exec_fault_clr[i] = tmr_fault_clr;

    assign dec_timer_ctl_fault_d[i]   = tmr_fault_d;
    assign dec_timer_ctl_fault_clr[i] = tmr_fault_clr;

    // Aggregate ALL TMR fault state signals
    assign tmr_fault_q[i]  = mubi_or(
      mubi_or(mubi_or3(ic_fault_q[i],   dmi_fault_q[i],  misc_fault_q[i]),
              mubi_or3(axi_fault_q[i],  iccm_fault_q[i], exec_fault_q[i])
      ),
      mubi_or(mubi_or(dccm_fault_q[i], pic_fault_q[i]),
              mubi_or(dec_timer_ctl_fault_q[i], dbg_core_rst_l_fault[i])
      )
    );

    // Store TMR fault
    assign tmr_fault_r_next =
      mubi_check_true(tmr_fault_clr) ? El2MuBiFalse : mubi_or3(tmr_fault_r, tmr_fault_q[i], recovery_fault_valid);

    el2_tmr_mubidff dff (.*, .din(tmr_fault_r_next), .dout(tmr_fault_r));

    // Connect the registered fault state output to fault state input. This way
    // all independent fault detection blocks can inform each other.
    assign tmr_fault_d = tmr_fault_r;

  end endgenerate

  // Aggregate fault status of each core to one fault signal
  assign tmr_fault = mubi_or3(tmr_fault_q[0], tmr_fault_q[1], tmr_fault_q[2]);

  //-------------------------------------------------------------------

  // Individual core fault status.
  // In case when there's less than 3 cores active the fault source cannot be
  // determined. Therefore mark all enabled cores as faulty
  generate for(genvar i=0; i<3; i=i+1) begin : fault_final
    assign tmr_core_fault[i] =
      mubi_check_true(tmr_mode) ? tmr_fault_q[i] : mubi_and(tmr_fault, core_active[i]);
  end endgenerate

  // Global, unrecoverable fault latch register
  el2_mubi_t tmr_fatal_d;
  el2_mubi_t tmr_fatal_next;

  rvtmr #($bits(el2_mubi_t)) tmr_fatal_voter (.I(tmr_core_fault), .O(tmr_fatal_d));
  assign tmr_fatal_next = mubi_or3(
      mubi_or(tmr_fatal, tmr_fatal_d),
      mubi_or(recovery_fault_valid, dma_axi_count_fatal),
      dbg_core_rst_l_critical
  );
  el2_tmr_mubidff tmr_fatal_dff (.*, .din(tmr_fatal_next), .dout(tmr_fatal));

  // Recovery fault latch register
  el2_mubi_t tmr_recovery_fault_next;
  assign tmr_recovery_fault_next = mubi_or(tmr_recovery_fault, recovery_fault_valid);
  el2_tmr_mubidff tmr_recovery_fault_dff (.*, .din(tmr_recovery_fault_next), .dout(tmr_recovery_fault));

  //-------------------------------------------------------------------
  // AXI incoming request transaction inhibit

  // Convert per-core LSU idle to multibit before voting so that a single
  // bit-flip after the voter cannot release the DMA inhibit.
  logic [$bits(el2_mubi_pkg::el2_mubi_t)-1:0] lsu_idle_any_mubi_veer[3];
  logic [$bits(el2_mubi_pkg::el2_mubi_t)-1:0] lsu_idle_any_mubi_voted;

  for (genvar i = 0; i < 3; i++) begin : g_lsu_idle_any_mubi
    assign lsu_idle_any_mubi_veer[i] = mubi_from_bool(lsu_idle_any_veer[i]);
  end

  rvtmr #($bits(el2_mubi_pkg::el2_mubi_t)) tmr_lsu_idle_voter (
    .I(lsu_idle_any_mubi_veer),
    .O(lsu_idle_any_mubi_voted)
  );
  assign lsu_idle_any_int = el2_mubi_pkg::el2_mubi_t'(lsu_idle_any_mubi_voted);

  el2_mubi_pkg::el2_mubi_t fsm_external_flag;

  // DMA is let through while the LSU is busy so that in-flight core accesses
  // can drain, but once the LSU has been seen idle during a fault the inhibit
  // is latched until the fault is cleared. Without the latch the inhibit would
  // drop in RESET_CPU, where output gating forces lsu_idle_any_veer to 0.
  el2_mubi_pkg::el2_mubi_t dma_inhibit_q;
  el2_mubi_pkg::el2_mubi_t dma_inhibit_next;

  assign dma_axi_inhibit   = mubi_and(fsm_external_flag, mubi_or(dma_inhibit_q, lsu_idle_any_int));
  assign dma_inhibit_next  = mubi_check_true(tmr_fault_clr) ? El2MuBiFalse : dma_axi_inhibit;
  el2_tmr_mubidff dma_inhibit_dff (.*, .din(dma_inhibit_next), .dout(dma_inhibit_q));

  //-------------------------------------------------------------------
  // Manual recovery request
  //
  // Requests from `tmr_recovery_init` are latched until the recovery FSM clears the faults.

  // Invalid `tmr_recovery_init` values are ignored
  el2_mubi_pkg::el2_mubi_t init_valid;
  assign init_valid = mubi_and(tmr_recovery_init, mubi_not(mubi_check_invalid(tmr_recovery_init)));

  el2_mubi_pkg::el2_mubi_t recovery_request;
  el2_tmr_fault_storage recovery_request_storage (
    .clk(clk),
    .rst_l(rst_l),
    .fault_i(init_valid),
    .fault_o(recovery_request),
    .clr_i(tmr_fault_clr)
  );

  // Recovery needs a majority, so it stays idle unless all 3 cores are active
  assign fsm_external_flag = mubi_and(tmr_mode, mubi_or(recovery_request, mubi_invalid_to_true(tmr_fault)));

  //-------------------------------------------------------------------

  // I/O inhibit signals. Outputs are inhibited during recovery and, to make
  // the complex fail-silent, permanently after a fatal fault
  el2_mubi_pkg::el2_mubi_t recovery_output_inhibit;
  el2_mubi_pkg::el2_mubi_t tmr_output_inhibit;

  assign tmr_output_inhibit = mubi_or(recovery_output_inhibit, tmr_fatal);

  el2_mubi_pkg::el2_mubi_t axi_output_inhibit;
  el2_mubi_pkg::el2_mubi_t dccm_output_inhibit;
  el2_mubi_pkg::el2_mubi_t dmi_output_inhibit;
  el2_mubi_pkg::el2_mubi_t exec_output_inhibit;
  el2_mubi_pkg::el2_mubi_t iccm_output_inhibit;
  el2_mubi_pkg::el2_mubi_t ic_output_inhibit;
  el2_mubi_pkg::el2_mubi_t misc_output_inhibit;
  el2_mubi_pkg::el2_mubi_t pic_output_inhibit;

  assign axi_output_inhibit  = tmr_output_inhibit;
  assign dccm_output_inhibit = tmr_output_inhibit;
  assign dmi_output_inhibit  = tmr_output_inhibit;
  assign exec_output_inhibit = tmr_output_inhibit;
  assign iccm_output_inhibit = tmr_output_inhibit;
  assign ic_output_inhibit   = tmr_output_inhibit;
  assign misc_output_inhibit = tmr_output_inhibit;
  assign pic_output_inhibit  = tmr_output_inhibit;

  //-------------------------------------------------------------------

  // Connect local memory export interface to allow using DCCM and ICCM modports
  assign local_ccm_export.clk = clk;

  assign mem_export      .clk                = clk;
  assign mem_export      .iccm_clken         = local_ccm_export.iccm_clken;
  assign mem_export      .iccm_wren_bank     = local_ccm_export.iccm_wren_bank;
  assign mem_export      .iccm_addr_bank     = local_ccm_export.iccm_addr_bank;
  assign mem_export      .iccm_bank_wr_data  = local_ccm_export.iccm_bank_wr_data;
  assign mem_export      .iccm_bank_wr_ecc   = local_ccm_export.iccm_bank_wr_ecc;
  assign local_ccm_export.iccm_bank_dout     = mem_export.      iccm_bank_dout;
  assign local_ccm_export.iccm_bank_ecc      = mem_export.      iccm_bank_ecc;

  assign mem_export      .dccm_clken         = local_ccm_export.dccm_clken;
  assign mem_export      .dccm_wren_bank     = local_ccm_export.dccm_wren_bank;
  assign mem_export      .dccm_addr_bank     = local_ccm_export.dccm_addr_bank;
  assign mem_export      .dccm_wr_data_bank  = local_ccm_export.dccm_wr_data_bank;
  assign mem_export      .dccm_wr_ecc_bank   = local_ccm_export.dccm_wr_ecc_bank;
  assign local_ccm_export.dccm_bank_dout     = mem_export      .dccm_bank_dout;
  assign local_ccm_export.dccm_bank_ecc      = mem_export      .dccm_bank_ecc;

  //-------------------------------------------------------------------

  el2_tmr_axi #(.pt(pt)) el2_tmr_axi_u (.*);
  el2_tmr_iccm #(.pt(pt)) el2_tmr_iccm_u (
    .iccm_export(local_ccm_export.veer_iccm),
    .iccm_export_veer(mem_export_veer.veer_iccm_sink),
    .*
  );
  el2_tmr_dccm #(.pt(pt)) el2_tmr_dccm_u (
    .dccm_export(local_ccm_export.veer_dccm),
    .dccm_export_veer(mem_export_veer.veer_dccm_sink),
    .*
  );
  el2_tmr_dmi el2_tmr_dmi_u (.*);
  el2_tmr_ic #(.pt(pt)) el2_tmr_ic_u (
    .icache_export(icache_export),
    .icache_export_veer(mem_export_veer.veer_icache_sink),
    .*
  );
  el2_tmr_pic el2_tmr_pic_u (.*);
  el2_tmr_complex_io el2_tmr_complex_io_u(
      .*
  );
  el2_tmr_complex_clk el2_tmr_complex_clk_u(.*);
  // Synchronize async inputs once, in 3 voted copies, so that all cores see
  // them change in the same cycle
  logic [6:0] async_in_sync[3];
  logic       nmi_int_sync;
  logic       timer_int_sync;
  logic       soft_int_sync;
  logic       i_cpu_halt_req_sync;
  logic       i_cpu_run_req_sync;
  logic       mpc_debug_halt_req_sync;
  logic       mpc_debug_run_req_sync;

  for (genvar i=0; i<3; i++) begin : async_in
    rvsyncss #(7) syncro_ff (
      .clk  (clk),
      .rst_l(rst_l),
      .din  ({nmi_int, timer_int, soft_int, i_cpu_halt_req, i_cpu_run_req, mpc_debug_halt_req, mpc_debug_run_req}),
      .dout (async_in_sync[i])
    );
  end

  rvtmr #(7) async_in_voter (
    .I(async_in_sync),
    .O({nmi_int_sync, timer_int_sync, soft_int_sync, i_cpu_halt_req_sync, i_cpu_run_req_sync,
        mpc_debug_halt_req_sync, mpc_debug_run_req_sync})
  );

  el2_tmr_exec_ctrl el2_tmr_exec_ctrl_u (
    .*,
    .i_cpu_halt_req    (i_cpu_halt_req_sync),
    .i_cpu_run_req     (i_cpu_run_req_sync),
    .mpc_debug_halt_req(mpc_debug_halt_req_sync),
    .mpc_debug_run_req (mpc_debug_run_req_sync)
  );
  el2_tmr_misc el2_tmr_misc_u (
    .*,
    .nmi_int  (nmi_int_sync),
    .timer_int(timer_int_sync),
    .soft_int (soft_int_sync)
  );
  el2_tmr_boot_configuration el2_tmr_boot_configuration_u (
    .core_active_i({core_active_0, core_active_1, core_active_2}),
    .core_active_o(core_active),
    .*
  );

  el2_tmr_recovery_fsm el2_tmr_recovery_fsm_u (
      .*,
      .faulty_core(tmr_core_fault),
      .external_flag(fsm_external_flag),
      .dma_pending(dma_axi_pending),
      .clear_external_flag(tmr_fault_clr),
      .sync_rst_l(sync_rst_l),
      .gate_outputs(recovery_output_inhibit),
      .pending(tmr_recovery_pending),
      .fatal_err(recovery_fault)
  );

  el2_tmr_dec_timer_ctl el2_tmr_dec_timer_ctl_u(
    .gclk(clk),
    .recovery_halt(mubi_check_true(tmr_recovery_pending)),
    .core_active(core_active),
    .*
  );

  // Cores
  for (genvar i=0;i < 3; i+=1) begin: cores
    logic dec_tlu_dccm_wr_readback_disable; // TODO: Is it needed?

    // Keep inactive cores in reset
    assign sync_rst_l_veer[i] = sync_rst_l & mubi_check_true(core_active[i]);

    // I/O inhibit
    logic  inh;
    assign inh = mubi_check_true(tmr_output_inhibit);

    // GPR recovery signals gating
    logic [31:0] recovery_gpr_rddata_veer_g;
    rvogate #(.WIDTH($bits(recovery_gpr_rddata_veer_g))) u_recovery_gpr_rddata_gate (.*, .din(recovery_gpr_rddata_veer_g),  .dout(recovery_gpr_rddata_veer[i]));

    // CSR recovery signals gating
    logic [31:0] recovery_csr_rddata_veer_g;
    rvogate #(.WIDTH($bits(recovery_csr_rddata_veer_g))) u_recovery_csr_rddata_gate (.*, .din(recovery_csr_rddata_veer_g),  .dout(recovery_csr_rddata_veer[i]));

    // MCPC recovery signals gating
    logic [31:0] recovery_pause_rddata_veer_g;
    logic        recovery_pause_state_rddata_veer_g;
    rvogate #(.WIDTH($bits(recovery_pause_rddata_veer_g))) u_recovery_pause_rdata_gate (
      .*,
      .din(recovery_pause_rddata_veer_g),
      .dout(recovery_pause_rddata_veer[i])
    );
    rvogate #(.WIDTH($bits(recovery_pause_state_rddata_veer_g))) u_recovery_pause_state_rdata_gate (
      .*,
      .din(recovery_pause_state_rddata_veer_g),
      .dout(recovery_pause_state_rddata_veer[i])
    );

    // Privilege mode recovery signal gating
    logic        recovery_priv_mode_rddata_veer_g;
    rvogate #(.WIDTH($bits(recovery_priv_mode_rddata_veer_g))) u_recovery_priv_mode_rdata_gate (
      .*,
      .din(recovery_priv_mode_rddata_veer_g),
      .dout(recovery_priv_mode_rddata_veer[i])
    );


    // Halt/run control gating & debug
    // Gates for debug_mode_status and debug_brkpt_status are inside el2_tmr_exec_ctl.sv
    logic o_cpu_halt_ack_veer_g;
    logic o_cpu_run_ack_veer_g;
    logic o_cpu_halt_status_veer_g;
    logic mpc_debug_halt_ack_veer_g;
    logic mpc_debug_run_ack_veer_g;
    rvogate #(.WIDTH(5)) u_run_halt_gate (
      .*,
      .din  ({o_cpu_halt_ack_veer_g, o_cpu_run_ack_veer_g, o_cpu_halt_status_veer_g,
              mpc_debug_halt_ack_veer_g, mpc_debug_run_ack_veer_g}),
      .dout ({o_cpu_halt_ack_veer[i], o_cpu_run_ack_veer[i], o_cpu_halt_status_veer[i],
              mpc_debug_halt_ack_veer[i], mpc_debug_run_ack_veer[i]})
    );

    // PC state gating
    logic [31:1] dec_tlu_npc_veer_g;
    rvogate #(.WIDTH($bits(dec_tlu_npc_veer_g))) u_dec_tlu_npc_gate (.*, .din(dec_tlu_npc_veer_g),  .dout(dec_tlu_npc_veer[i]));

    // Internal timer
    logic active_state_ungated;
    logic lsu_idle_any_ungated;
    logic dec_tlu_dec_clk_override_ungated;
    logic dec_csr_wen_r_mod_ungated;
    logic [11:0] dec_csr_wraddr_r_ungated;
    logic [31:0] dec_csr_wrdata_r_ungated;
    logic csr_mitctl0_ungated;
    logic csr_mitctl1_ungated;
    logic csr_mitb0_ungated;
    logic csr_mitb1_ungated;
    logic csr_mitcnt0_ungated;
    logic csr_mitcnt1_ungated;
    logic dec_pause_state_ungated;
    logic dec_tlu_pmu_fw_halted_ungated;
    logic internal_dbg_halt_timers_ungated;

    rvogate #(1) u_active_state_gate (.*, .din(active_state_ungated), .dout(active_state_veer[i]));
    rvogate #(1) u_lsu_idle_any_gate (.*, .din(lsu_idle_any_ungated), .dout(lsu_idle_any_veer[i]));
    rvogate #(1) u_dec_tlu_dec_clk_override_gate (.*, .din(dec_tlu_dec_clk_override_ungated), .dout(dec_tlu_dec_clk_override_veer[i]));
    rvogate #(1) u_dec_csr_wen_r_mod_gate (.*, .din(dec_csr_wen_r_mod_ungated), .dout(dec_csr_wen_r_mod_veer[i]));
    rvogate #(12) u_dec_csr_wraddr_r_gate (.*, .din(dec_csr_wraddr_r_ungated), .dout(dec_csr_wraddr_r_veer[i]));
    rvogate #(32) u_dec_csr_wrdata_r_gate (.*, .din(dec_csr_wrdata_r_ungated), .dout(dec_csr_wrdata_r_veer[i]));
    rvogate #(1) u_csr_mitctl0_gate (.*, .din(csr_mitctl0_ungated), .dout(csr_mitctl0_veer[i]));
    rvogate #(1) u_csr_mitctl1_gate (.*, .din(csr_mitctl1_ungated), .dout(csr_mitctl1_veer[i]));
    rvogate #(1) u_csr_mitb0_gate (.*, .din(csr_mitb0_ungated), .dout(csr_mitb0_veer[i]));
    rvogate #(1) u_csr_mitb1_gate (.*, .din(csr_mitb1_ungated), .dout(csr_mitb1_veer[i]));
    rvogate #(1) u_csr_mitcnt0_gate (.*, .din(csr_mitcnt0_ungated), .dout(csr_mitcnt0_veer[i]));
    rvogate #(1) u_csr_mitcnt1_gate (.*, .din(csr_mitcnt1_ungated), .dout(csr_mitcnt1_veer[i]));
    rvogate #(1) u_dec_pause_state_gate (.*, .din(dec_pause_state_ungated), .dout(dec_pause_state_veer[i]));
    rvogate #(1) u_dec_tlu_pmu_fw_halted_gate (.*, .din(dec_tlu_pmu_fw_halted_ungated), .dout(dec_tlu_pmu_fw_halted_veer[i]));
    rvogate #(1) u_internal_dbg_halt_timers_gate (.*, .din(internal_dbg_halt_timers_ungated), .dout(internal_dbg_halt_timers_veer[i]));
    rvogate #(1) u_dbg_core_rst_l_gate (.*, .din(~dbg_core_rst_l_ungated[i]), .dout(dbg_core_rst_neg_l[i]));

    assign dbg_core_rst_l[i] = ~dbg_core_rst_neg_l[i];

    // VeeR core
    el2_veer #(.pt(pt)) veer (
        .clk(clk_veer[i]),
        .rst_l(rst_l & sync_rst_l_veer[i]),
        .dbg_rst_l(dbg_rst_l & sync_rst_l_veer[i]),
        .rst_vec(rst_vec_veer[i]),
        .nmi_int(nmi_int_veer[i]),
        .nmi_vec(nmi_vec_veer[i]),
        .core_rst_l(core_rst_l_veer[i]),
        .active_state(active_state_ungated),
        .lsu_idle_any(lsu_idle_any_ungated),
        .active_l2clk(active_l2clk_veer[i]),
        .free_l2clk(free_l2clk_veer[i]),
        .trace_rv_i_insn_ip(trace_rv_i_insn_ip_veer[i]),
        .trace_rv_i_address_ip(trace_rv_i_address_ip_veer[i]),
        .trace_rv_i_valid_ip(trace_rv_i_valid_ip_veer[i]),
        .trace_rv_i_exception_ip(trace_rv_i_exception_ip_veer[i]),
        .trace_rv_i_ecause_ip(trace_rv_i_ecause_ip_veer[i]),
        .trace_rv_i_interrupt_ip(trace_rv_i_interrupt_ip_veer[i]),
        .trace_rv_i_tval_ip(trace_rv_i_tval_ip_veer[i]),
        .dec_tlu_dec_clk_override(dec_tlu_dec_clk_override_ungated),
        .dccm_clk_override(dccm_clk_override_veer[i]),
        .icm_clk_override(icm_clk_override_veer[i]),
        .dec_tlu_core_ecc_disable(dec_tlu_core_ecc_disable_veer[i]),
        .i_cpu_halt_req(i_cpu_halt_req_veer[i]),
        .i_cpu_run_req(i_cpu_run_req_veer[i]),
        .o_cpu_halt_ack(o_cpu_halt_ack_veer_g),
        .o_cpu_halt_status(o_cpu_halt_status_veer_g),
        .o_cpu_run_ack(o_cpu_run_ack_veer_g),
        .o_debug_mode_status(o_debug_mode_status_veer[i]),
        .core_id(core_id),
        .mpc_debug_halt_req(mpc_debug_halt_req_veer[i]),
        .mpc_debug_run_req(mpc_debug_run_req_veer[i]),
        .mpc_reset_run_req(mpc_reset_run_req_veer[i]),
        .mpc_debug_halt_ack(mpc_debug_halt_ack_veer_g),
        .mpc_debug_run_ack(mpc_debug_run_ack_veer_g),
        .debug_brkpt_status(debug_brkpt_status_veer[i]),
        .dec_tlu_perfcnt0(dec_tlu_perfcnt0_veer[i]),
        .dec_tlu_perfcnt1(dec_tlu_perfcnt1_veer[i]),
        .dec_tlu_perfcnt2(dec_tlu_perfcnt2_veer[i]),
        .dec_tlu_perfcnt3(dec_tlu_perfcnt3_veer[i]),
        .dccm_wren(dccm_wren_veer[i]),
        .dccm_rden(dccm_rden_veer[i]),
        .dccm_wr_addr_lo(dccm_wr_addr_lo_veer[i]),
        .dccm_wr_addr_hi(dccm_wr_addr_hi_veer[i]),
        .dccm_rd_addr_lo(dccm_rd_addr_lo_veer[i]),
        .dccm_rd_addr_hi(dccm_rd_addr_hi_veer[i]),
        .dccm_wr_data_lo(dccm_wr_data_lo_veer[i]),
        .dccm_wr_data_hi(dccm_wr_data_hi_veer[i]),
        .dccm_rd_data_lo(dccm_rd_data_lo_veer[i]),
        .dccm_rd_data_hi(dccm_rd_data_hi_veer[i]),
        .iccm_rw_addr(iccm_rw_addr_veer[i]),
        .iccm_wren(iccm_wren_veer[i]),
        .iccm_rden(iccm_rden_veer[i]),
        .iccm_wr_size(iccm_wr_size_veer[i]),
        .iccm_wr_data(iccm_wr_data_veer[i]),
        .iccm_buf_correct_ecc(iccm_buf_correct_ecc_veer[i]),
        .iccm_correction_state(iccm_correction_state_veer[i]),
        .iccm_rd_data_ecc(iccm_rd_data_ecc_veer[i]),
        .ic_rw_addr(ic_rw_addr_veer[i]),
        .ic_tag_valid(ic_tag_valid_veer[i]),
        .ic_wr_en(ic_wr_en_veer[i]),
        .ic_rd_en(ic_rd_en_veer[i]),
        .ic_wr_data(ic_wr_data_veer[i]),
        .ic_rd_data (ic_rd_data_veer[i]),
        .ic_debug_rd_data (ic_debug_rd_data_veer[i]),
        .ictag_debug_rd_data(ictag_debug_rd_data_veer[i]),
        .ic_debug_wr_data(ic_debug_wr_data_veer[i]),
        .ic_debug_addr(ic_debug_addr_veer[i]),
        .ic_debug_rd_en(ic_debug_rd_en_veer[i]),
        .ic_debug_wr_en(ic_debug_wr_en_veer[i]),
        .ic_debug_tag_array(ic_debug_tag_array_veer[i]),
        .ic_debug_way(ic_debug_way_veer[i]),
        .ic_rd_hit(ic_rd_hit_veer[i]),
        .ic_tag_perr(ic_tag_perr_veer[i]),
        .lsu_axi_awvalid(lsu_axi_awvalid_veer[i]),
        .lsu_axi_awready(lsu_axi_awready_veer[i]),
        .lsu_axi_awid(lsu_axi_awid_veer[i]),
        .lsu_axi_awaddr(lsu_axi_awaddr_veer[i]),
        .lsu_axi_awregion(lsu_axi_awregion_veer[i]),
        .lsu_axi_awlen(lsu_axi_awlen_veer[i]),
        .lsu_axi_awsize(lsu_axi_awsize_veer[i]),
        .lsu_axi_awburst(lsu_axi_awburst_veer[i]),
        .lsu_axi_awlock(lsu_axi_awlock_veer[i]),
        .lsu_axi_awcache(lsu_axi_awcache_veer[i]),
        .lsu_axi_awprot(lsu_axi_awprot_veer[i]),
        .lsu_axi_awqos(lsu_axi_awqos_veer[i]),
        .lsu_axi_wvalid(lsu_axi_wvalid_veer[i]),
        .lsu_axi_wready(lsu_axi_wready_veer[i]),
        .lsu_axi_wdata(lsu_axi_wdata_veer[i]),
        .lsu_axi_wstrb(lsu_axi_wstrb_veer[i]),
        .lsu_axi_wlast(lsu_axi_wlast_veer[i]),
        .lsu_axi_bvalid(lsu_axi_bvalid_veer[i]),
        .lsu_axi_bready(lsu_axi_bready_veer[i]),
        .lsu_axi_bresp(lsu_axi_bresp_veer[i]),
        .lsu_axi_bid(lsu_axi_bid_veer[i]),
        .lsu_axi_arvalid(lsu_axi_arvalid_veer[i]),
        .lsu_axi_arready(lsu_axi_arready_veer[i]),
        .lsu_axi_arid(lsu_axi_arid_veer[i]),
        .lsu_axi_araddr(lsu_axi_araddr_veer[i]),
        .lsu_axi_arregion(lsu_axi_arregion_veer[i]),
        .lsu_axi_arlen(lsu_axi_arlen_veer[i]),
        .lsu_axi_arsize(lsu_axi_arsize_veer[i]),
        .lsu_axi_arburst(lsu_axi_arburst_veer[i]),
        .lsu_axi_arlock(lsu_axi_arlock_veer[i]),
        .lsu_axi_arcache(lsu_axi_arcache_veer[i]),
        .lsu_axi_arprot(lsu_axi_arprot_veer[i]),
        .lsu_axi_arqos(lsu_axi_arqos_veer[i]),
        .lsu_axi_rvalid(lsu_axi_rvalid_veer[i]),
        .lsu_axi_rready(lsu_axi_rready_veer[i]),
        .lsu_axi_rid(lsu_axi_rid_veer[i]),
        .lsu_axi_rdata(lsu_axi_rdata_veer[i]),
        .lsu_axi_rresp(lsu_axi_rresp_veer[i]),
        .lsu_axi_rlast(lsu_axi_rlast_veer[i]),
        .ifu_axi_awvalid(ifu_axi_awvalid_veer[i]),
        .ifu_axi_awready(ifu_axi_awready_veer[i]),
        .ifu_axi_awid(ifu_axi_awid_veer[i]),
        .ifu_axi_awaddr(ifu_axi_awaddr_veer[i]),
        .ifu_axi_awregion(ifu_axi_awregion_veer[i]),
        .ifu_axi_awlen(ifu_axi_awlen_veer[i]),
        .ifu_axi_awsize(ifu_axi_awsize_veer[i]),
        .ifu_axi_awburst(ifu_axi_awburst_veer[i]),
        .ifu_axi_awlock(ifu_axi_awlock_veer[i]),
        .ifu_axi_awcache(ifu_axi_awcache_veer[i]),
        .ifu_axi_awprot(ifu_axi_awprot_veer[i]),
        .ifu_axi_awqos(ifu_axi_awqos_veer[i]),
        .ifu_axi_wvalid(ifu_axi_wvalid_veer[i]),
        .ifu_axi_wready(ifu_axi_wready_veer[i]),
        .ifu_axi_wdata(ifu_axi_wdata_veer[i]),
        .ifu_axi_wstrb(ifu_axi_wstrb_veer[i]),
        .ifu_axi_wlast(ifu_axi_wlast_veer[i]),
        .ifu_axi_bvalid(ifu_axi_bvalid_veer[i]),
        .ifu_axi_bready(ifu_axi_bready_veer[i]),
        .ifu_axi_bresp(ifu_axi_bresp_veer[i]),
        .ifu_axi_bid(ifu_axi_bid_veer[i]),
        .ifu_axi_arvalid(ifu_axi_arvalid_veer[i]),
        .ifu_axi_arready(ifu_axi_arready_veer[i]),
        .ifu_axi_arid(ifu_axi_arid_veer[i]),
        .ifu_axi_araddr(ifu_axi_araddr_veer[i]),
        .ifu_axi_arregion(ifu_axi_arregion_veer[i]),
        .ifu_axi_arlen(ifu_axi_arlen_veer[i]),
        .ifu_axi_arsize(ifu_axi_arsize_veer[i]),
        .ifu_axi_arburst(ifu_axi_arburst_veer[i]),
        .ifu_axi_arlock(ifu_axi_arlock_veer[i]),
        .ifu_axi_arcache(ifu_axi_arcache_veer[i]),
        .ifu_axi_arprot(ifu_axi_arprot_veer[i]),
        .ifu_axi_arqos(ifu_axi_arqos_veer[i]),
        .ifu_axi_rvalid(ifu_axi_rvalid_veer[i]),
        .ifu_axi_rready(ifu_axi_rready_veer[i]),
        .ifu_axi_rid(ifu_axi_rid_veer[i]),
        .ifu_axi_rdata(ifu_axi_rdata_veer[i]),
        .ifu_axi_rresp(ifu_axi_rresp_veer[i]),
        .ifu_axi_rlast(ifu_axi_rlast_veer[i]),
        .sb_axi_awvalid(sb_axi_awvalid_veer[i]),
        .sb_axi_awready(sb_axi_awready_veer[i]),
        .sb_axi_awid(sb_axi_awid_veer[i]),
        .sb_axi_awaddr(sb_axi_awaddr_veer[i]),
        .sb_axi_awregion(sb_axi_awregion_veer[i]),
        .sb_axi_awlen(sb_axi_awlen_veer[i]),
        .sb_axi_awsize(sb_axi_awsize_veer[i]),
        .sb_axi_awburst(sb_axi_awburst_veer[i]),
        .sb_axi_awlock(sb_axi_awlock_veer[i]),
        .sb_axi_awcache(sb_axi_awcache_veer[i]),
        .sb_axi_awprot(sb_axi_awprot_veer[i]),
        .sb_axi_awqos(sb_axi_awqos_veer[i]),
        .sb_axi_wvalid(sb_axi_wvalid_veer[i]),
        .sb_axi_wready(sb_axi_wready_veer[i]),
        .sb_axi_wdata(sb_axi_wdata_veer[i]),
        .sb_axi_wstrb(sb_axi_wstrb_veer[i]),
        .sb_axi_wlast(sb_axi_wlast_veer[i]),
        .sb_axi_bvalid(sb_axi_bvalid_veer[i]),
        .sb_axi_bready(sb_axi_bready_veer[i]),
        .sb_axi_bresp(sb_axi_bresp_veer[i]),
        .sb_axi_bid(sb_axi_bid_veer[i]),
        .sb_axi_arvalid(sb_axi_arvalid_veer[i]),
        .sb_axi_arready(sb_axi_arready_veer[i]),
        .sb_axi_arid(sb_axi_arid_veer[i]),
        .sb_axi_araddr(sb_axi_araddr_veer[i]),
        .sb_axi_arregion(sb_axi_arregion_veer[i]),
        .sb_axi_arlen(sb_axi_arlen_veer[i]),
        .sb_axi_arsize(sb_axi_arsize_veer[i]),
        .sb_axi_arburst(sb_axi_arburst_veer[i]),
        .sb_axi_arlock(sb_axi_arlock_veer[i]),
        .sb_axi_arcache(sb_axi_arcache_veer[i]),
        .sb_axi_arprot(sb_axi_arprot_veer[i]),
        .sb_axi_arqos(sb_axi_arqos_veer[i]),
        .sb_axi_rvalid(sb_axi_rvalid_veer[i]),
        .sb_axi_rready(sb_axi_rready_veer[i]),
        .sb_axi_rid(sb_axi_rid_veer[i]),
        .sb_axi_rdata(sb_axi_rdata_veer[i]),
        .sb_axi_rresp(sb_axi_rresp_veer[i]),
        .sb_axi_rlast(sb_axi_rlast_veer[i]),
        .dma_axi_awvalid(dma_axi_awvalid_veer[i]),
        .dma_axi_awready(dma_axi_awready_veer[i]),
        .dma_axi_awid(dma_axi_awid_veer[i]),
        .dma_axi_awaddr(dma_axi_awaddr_veer[i]),
        .dma_axi_awsize(dma_axi_awsize_veer[i]),
        .dma_axi_awprot(dma_axi_awprot_veer[i]),
        .dma_axi_awlen(dma_axi_awlen_veer[i]),
        .dma_axi_awburst(dma_axi_awburst_veer[i]),
        .dma_axi_wvalid(dma_axi_wvalid_veer[i]),
        .dma_axi_wready(dma_axi_wready_veer[i]),
        .dma_axi_wdata(dma_axi_wdata_veer[i]),
        .dma_axi_wstrb(dma_axi_wstrb_veer[i]),
        .dma_axi_wlast(dma_axi_wlast_veer[i]),
        .dma_axi_bvalid(dma_axi_bvalid_veer[i]),
        .dma_axi_bready(dma_axi_bready_veer[i]),
        .dma_axi_bresp(dma_axi_bresp_veer[i]),
        .dma_axi_bid(dma_axi_bid_veer[i]),
        .dma_axi_arvalid(dma_axi_arvalid_veer[i]),
        .dma_axi_arready(dma_axi_arready_veer[i]),
        .dma_axi_arid(dma_axi_arid_veer[i]),
        .dma_axi_araddr(dma_axi_araddr_veer[i]),
        .dma_axi_arsize(dma_axi_arsize_veer[i]),
        .dma_axi_arprot(dma_axi_arprot_veer[i]),
        .dma_axi_arlen(dma_axi_arlen_veer[i]),
        .dma_axi_arburst(dma_axi_arburst_veer[i]),
        .dma_axi_rvalid(dma_axi_rvalid_veer[i]),
        .dma_axi_rready(dma_axi_rready_veer[i]),
        .dma_axi_rid(dma_axi_rid_veer[i]),
        .dma_axi_rdata(dma_axi_rdata_veer[i]),
        .dma_axi_rresp(dma_axi_rresp_veer[i]),
        .dma_axi_rlast(dma_axi_rlast_veer[i]),
        .lsu_bus_clk_en(lsu_bus_clk_en),
        .ifu_bus_clk_en(ifu_bus_clk_en),
        .dbg_bus_clk_en(dbg_bus_clk_en),
        .dma_bus_clk_en(dma_bus_clk_en),
        .dmi_reg_en(dmi_reg_en_veer[i] | ~sync_rst_l_veer[i]),
        .dmi_reg_addr(dmi_reg_addr_veer[i]),
        .dmi_reg_wr_en(dmi_reg_wr_en_veer[i]),
        .dmi_reg_wdata(dmi_reg_wdata_veer[i]),
        .dmi_reg_rdata(dmi_reg_rdata_veer[i]),
        .iccm_ecc_single_error(iccm_ecc_single_error_veer[i]),
        .iccm_ecc_double_error(iccm_ecc_double_error_veer[i]),
        .dccm_ecc_single_error(dccm_ecc_single_error_veer[i]),
        .dccm_ecc_double_error(dccm_ecc_double_error_veer[i]),
        .dccm_write_readback_error(dccm_write_readback_error_veer[i]),
        .recovery_gpr_en(recovery_gpr_en_veer[i]),
        .recovery_gpr_wen(recovery_gpr_wen_veer[i]),
        .recovery_gpr_wraddr(recovery_gpr_wraddr_veer[i]),
        .recovery_gpr_wrdata(recovery_gpr_wrdata_veer[i]),
        .recovery_gpr_rdaddr(recovery_gpr_rdaddr_veer[i]),
        .recovery_gpr_rddata(recovery_gpr_rddata_veer_g),
        .recovery_csr_en(recovery_csr_en_veer[i]),
        .recovery_csr_wen(recovery_csr_wen_veer[i]),
        .recovery_csr_wraddr(recovery_csr_wraddr_veer[i]),
        .recovery_csr_wrdata(recovery_csr_wrdata_veer[i]),
        .recovery_csr_rdaddr(recovery_csr_rdaddr_veer[i]),
        .recovery_csr_rddata(recovery_csr_rddata_veer_g),
        .recovery_pause_rddata(recovery_pause_rddata_veer_g),
        .recovery_pause_state_rddata(recovery_pause_state_rddata_veer_g),
        .recovery_pause_write(recovery_pause_write_veer[i]),
        .recovery_pause_wrdata(recovery_pause_wrdata_veer[i]),
        .recovery_pause_state_wrdata(recovery_pause_state_wrdata_veer[i]),
        .recovery_priv_mode_rddata(recovery_priv_mode_rddata_veer_g),
        .recovery_priv_mode_write(recovery_priv_mode_write_veer[i]),
        .recovery_priv_mode_wrdata(recovery_priv_mode_wrdata_veer[i]),
        .dec_tlu_force_halt(dec_tlu_force_halt_veer[i]),
        .dec_tlu_bus_clk_override(dec_tlu_bus_clk_override_veer[i]),
        .dec_tlu_dccm_wr_readback_disable(dec_tlu_dccm_wr_readback_disable),
        .dec_tlu_npc(dec_tlu_npc_veer_g),
        .dec_csr_wen_r_mod_tmr(dec_csr_wen_r_mod_ungated),
        .dec_csr_wraddr_r_tmr(dec_csr_wraddr_r_ungated),
        .dec_csr_wrdata_r_tmr(dec_csr_wrdata_r_ungated),
        .csr_mitctl0_tmr(csr_mitctl0_ungated),
        .csr_mitctl1_tmr(csr_mitctl1_ungated),
        .csr_mitb0_tmr(csr_mitb0_ungated),
        .csr_mitb1_tmr(csr_mitb1_ungated),
        .csr_mitcnt0_tmr(csr_mitcnt0_ungated),
        .csr_mitcnt1_tmr(csr_mitcnt1_ungated),
        .dec_pause_state_tmr(dec_pause_state_ungated),
        .dec_tlu_pmu_fw_halted_tmr(dec_tlu_pmu_fw_halted_ungated),
        .internal_dbg_halt_timers_tmr(internal_dbg_halt_timers_ungated),
        .dec_timer_rddata_d_tmr(dec_timer_rddata_d_veer[i]),
        .dec_timer_read_d_tmr(dec_timer_read_d_veer[i]),
        .dec_timer_t0_pulse_tmr(dec_timer_t0_pulse_veer[i]),
        .dec_timer_t1_pulse_tmr(dec_timer_t1_pulse_veer[i]),
        .dbg_core_rst_l(dbg_core_rst_l_ungated[i]),
        .pic_clk_override(pic_clk_override_veer[i]),
        .pic_io_clk_override(pic_io_clk_override_veer[i]),
        .picm_rdaddr(picm_rdaddr_veer[i]),
        .picm_wraddr(picm_wraddr_veer[i]),
        .picm_wr_data(picm_wr_data_veer[i]),
        .picm_wren(picm_wren_veer[i]),
        .picm_rden(picm_rden_veer[i]),
        .picm_mken(picm_mken_veer[i]),
        .dec_tlu_meicurpl(meicurpl_veer[i]),
        .dec_tlu_meipt(meipt_veer[i]),
        .mexintpend(mexintpend_veer[i]),
        .pic_pl(pic_pl_veer[i]),
        .pic_claimid(pic_claimid_veer[i]),
        .picm_rd_data(picm_rd_data_veer[i]),
        .mhwakeup(mhwakeup_veer[i]),
        .timer_int(timer_int_veer[i]),
        .soft_int(soft_int_veer[i]),
        .scan_mode(scan_mode)
      );

    // Instantiate the mem
    el2_mem  #(.pt(pt)) mem (
        .clk(active_l2clk_veer[i]),
        .rst_l(core_rst_l_veer[i]),
        .dccm_clk_override(dccm_clk_override_veer[i]),
        .icm_clk_override(icm_clk_override_veer[i]),
        .dec_tlu_core_ecc_disable(dec_tlu_core_ecc_disable_veer[i]),
        .dccm_wren(dccm_wren_veer[i]),
        .dccm_rden(dccm_rden_veer[i]),
        .dccm_wr_addr_lo(dccm_wr_addr_lo_veer[i]),
        .dccm_wr_addr_hi(dccm_wr_addr_hi_veer[i]),
        .dccm_rd_addr_lo(dccm_rd_addr_lo_veer[i]),
        .dccm_rd_addr_hi(dccm_rd_addr_hi_veer[i]),
        .dccm_wr_data_lo(dccm_wr_data_lo_veer[i]),
        .dccm_wr_data_hi(dccm_wr_data_hi_veer[i]),
        .dccm_rd_data_lo(dccm_rd_data_lo_veer[i]),
        .dccm_rd_data_hi(dccm_rd_data_hi_veer[i]),
        .iccm_rw_addr(iccm_rw_addr_veer[i]),
        .iccm_buf_correct_ecc(iccm_buf_correct_ecc_veer[i]),
        .iccm_correction_state(iccm_correction_state_veer[i]),
        .iccm_wren(iccm_wren_veer[i]),
        .iccm_rden(iccm_rden_veer[i]),
        .iccm_wr_size(iccm_wr_size_veer[i]),
        .iccm_wr_data(iccm_wr_data_veer[i]),
        .iccm_rd_data_ecc(iccm_rd_data_ecc_veer[i]),
        .ic_rw_addr(ic_rw_addr_veer[i]),
        .ic_tag_valid(ic_tag_valid_veer[i]),
        .ic_wr_en(ic_wr_en_veer[i]),
        .ic_rd_en(ic_rd_en_veer[i]),
        .ic_wr_data(ic_wr_data_veer[i]),
        .ic_debug_wr_data(ic_debug_wr_data_veer[i]),
        .ic_debug_rd_data(ic_debug_rd_data_veer[i]),
        .ic_debug_addr(ic_debug_addr_veer[i]),
        .ic_debug_rd_en(ic_debug_rd_en_veer[i]),
        .ic_debug_wr_en(ic_debug_wr_en_veer[i]),
        .ic_debug_tag_array(ic_debug_tag_array_veer[i]),
        .ic_debug_way(ic_debug_way_veer[i]),
        .ic_rd_data(ic_rd_data_veer[i]),
        .ictag_debug_rd_data(ictag_debug_rd_data_veer[i]),
        .ic_rd_hit(ic_rd_hit_veer[i]),
        .ic_tag_perr(ic_tag_perr_veer[i]),
        .mem_export(mem_export_veer[i].veer_sram_src),
        .icache_export(mem_export_veer[i].veer_icache_src),
        .scan_mode(scan_mode)
      );
  end

  el2_tmr_voter dbg_core_rst_l_voter (
      .in_a(dbg_core_rst_l[0]),
      .in_b(dbg_core_rst_l[1]),
      .in_c(dbg_core_rst_l[2]),
      .en_a(core_active_0),
      .en_b(core_active_1),
      .en_c(core_active_2),
      .out(dbg_core_rst_l_voted),
      .fault_a(dbg_core_rst_l_fault[0]),
      .fault_b(dbg_core_rst_l_fault[1]),
      .fault_c(dbg_core_rst_l_fault[2]),
      .critical(dbg_core_rst_l_critical)
  );

  // Common PIC for all the VeeRs instances
  // PIC reset is handled by external reset input and voted debug reset
  logic  pic_rst_l;
  assign pic_rst_l = rst_l & dbg_core_rst_l_voted;

`ifdef RV_ASSERT_ON
  property pic_rst_prop;
    @(posedge clk) (pic_rst_l == (rst_l & dbg_core_rst_l_voted));
  endproperty
  assert_pic_rst: assert property (pic_rst_prop) else $error("ERROR: Incorrect PIC reset behaviour! pic_rst_l=%b rst_l=%b dbg_core_rst_l_voted=%b", pic_rst_l, rst_l, dbg_core_rst_l_voted);
`endif

  el2_pic_ctrl  #(.pt(pt)) pic_ctrl_inst (
    .clk(free_l2clk),
    .free_clk(free_clk),
    .clk_override(pic_clk_override_int),
    .io_clk_override(pic_io_clk_override_int),
    .picm_rdaddr(picm_rdaddr_int),
    .picm_wraddr(picm_wraddr_int),
    .picm_wr_data(picm_wr_data_int),
    .picm_wren(picm_wren_int),
    .picm_rden(picm_rden_int),
    .picm_rd_data(picm_rd_data_int),
    .picm_mken(picm_mken_int),
    .mexintpend(mexintpend_int),
    .mhwakeup(mhwakeup_int),
    .extintsrc_req({extintsrc_req[pt.PIC_TOTAL_INT:1],1'b0}),
    .pl(pic_pl_int[3:0]),
    .claimid(pic_claimid_int[7:0]),
    .meicurpl(meicurpl_int[3:0]),
    .meipt(meipt_int[3:0]),
    .rst_l(pic_rst_l),
    .*
  );
endmodule
`endif

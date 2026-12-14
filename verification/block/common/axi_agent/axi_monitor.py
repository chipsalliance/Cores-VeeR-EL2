#
# Copyright (c) 2026 Antmicro
# SPDX-License-Identifier: Apache-2.0

import cocotb
from cocotb.queue import QueueEmpty
from cocotb.triggers import FallingEdge, First, RisingEdge
from cocotb.utils import get_sim_time
from cocotbext.axi.axi_channels import (
    AxiARMonitor,
    AxiAWMonitor,
    AxiBMonitor,
    AxiRMonitor,
    AxiWMonitor,
)
from pyuvm import *

from .axi_item import *

__all__ = ["AxiWriteMonitor", "AxiReadMonitor", "AxiMonitor"]

# ==============================================================================


class AxiChannelsMonitor(uvm_monitor):
    """
    Common base of the AXI write and read channel monitors: reset handling
    and anomaly reporting.

    With expect_faults set the bus carries fault-injected traffic, so
    anomalies are expected: they are logged at debug level instead of error,
    and transactions still incomplete at reset are sent to tr_ap (marked
    incomplete) so that per-bus transaction counts stay aligned.
    """

    def __init__(self, *args, **kwargs):
        self.bfm_args = kwargs.pop("bfm_args")
        self.expect_faults = kwargs.pop("expect_faults", False)
        super().__init__(*args, **kwargs)

    def build_phase(self):
        self.tr_ap = uvm_analysis_port("tr_ap", self)  # Transactions
        self.anomaly_ap = uvm_analysis_port("anomaly_ap", self)  # Anomalies

    def channel_monitors(self):
        raise NotImplementedError()

    def clear_state(self):
        self.pending = dict()

    def report_anomaly(self, kind, text):
        log = self.logger.debug if self.expect_faults else self.logger.error
        log(text)
        self.anomaly_ap.write(AxiAnomaly(get_sim_time(units="ps"), kind, text))

    def flush_incomplete(self):
        # Report pending transactions, in the order they were issued in
        incomplete = [tr for trs in self.pending.values() for tr in trs]
        incomplete.sort(key=lambda tr: self.request(tr).timestamp)

        for tr in incomplete:
            tr.incomplete = True
            self.report_anomaly("incomplete", f"Transaction incomplete at reset:\n{tr}")
            if self.expect_faults:
                self.tr_ap.write(tr)

    def request(self, tr):
        raise NotImplementedError()

    async def reset_watcher(self):
        reset = self.bfm_args["reset"]
        active = self.bfm_args["reset_active_level"]
        assert_edge = FallingEdge(reset) if active == 0 else RisingEdge(reset)

        while True:
            await assert_edge

            # Clear pending state and drain channel monitor queues
            self.flush_incomplete()
            self.clear_state()
            for mon in self.channel_monitors():
                mon.clear()


# ==============================================================================


class AxiWriteMonitor(AxiChannelsMonitor):
    """
    AXI Write channels monitor
    """

    def build_phase(self):
        super().build_phase()

        bus = self.bfm_args["bus"]
        args = self.bfm_args.copy()

        # Create monitors, connect them to relevant buses
        args["bus"] = bus.write.aw
        self.aw_mon = AxiAWMonitor(**args)

        args["bus"] = bus.write.w
        self.w_mon = AxiWMonitor(**args)

        args["bus"] = bus.write.b
        self.b_mon = AxiBMonitor(**args)

        self.aw_ap = uvm_analysis_port("aw_ap", self)  # AW
        self.w_ap = uvm_analysis_port("w_ap", self)  # W
        self.b_ap = uvm_analysis_port("b_ap", self)  # B

    def channel_monitors(self):
        return (self.aw_mon, self.w_mon, self.b_mon)

    def clear_state(self):
        super().clear_state()
        self.current = None
        self.w_items = []

    def request(self, tr):
        return tr.aw

    async def run_phase(self):
        self.clear_state()
        cocotb.start_soon(self.reset_watcher())

        while True:

            # Wait for any monitor to receive something
            await First(
                self.aw_mon.active_event.wait(),
                self.w_mon.active_event.wait(),
                self.b_mon.active_event.wait(),
            )

            # Get timestamp. FIXME: This may be off from the actual item
            # reported by a cocotbext-axi monitor
            timestamp = get_sim_time(units="ps")

            # Got AW
            try:
                aw_item = self.aw_mon.recv_nowait()
                self.logger.debug(str(aw_item))

                aw_uvm_item = AxiAWItem(aw_item, timestamp)
                self.aw_ap.write(aw_uvm_item)

                # Create a new pending transaction
                tr = AxiWriteTransaction()
                tr.aw = aw_uvm_item

                # Append any previously connected W items
                tr.w = self.w_items
                self.w_items = []

                # Store the transaction
                awid = int(aw_item.awid)
                if awid not in self.pending:
                    self.pending[awid] = []

                self.pending[awid].append(tr)
                self.current = tr

            except QueueEmpty:
                pass

            # Got W
            try:
                w_item = self.w_mon.recv_nowait()
                self.logger.debug(str(w_item))

                w_uvm_item = AxiWItem(w_item, timestamp)
                self.w_ap.write(w_uvm_item)

                if self.current is None:
                    self.w_items.append(w_uvm_item)
                else:
                    self.current.w.append(w_uvm_item)

            except QueueEmpty:
                pass

            # Got B
            try:
                b_item = self.b_mon.recv_nowait()
                self.logger.debug(str(b_item))

                b_uvm_item = AxiBItem(b_item, timestamp)
                self.b_ap.write(b_uvm_item)

                # Find pending transaction
                bid = int(b_item.bid)
                trs = self.pending.get(bid, None)
                if not trs:
                    self.report_anomaly("orphan", f"No pending transaction for BID {b_item.bid}")

                else:
                    # Remove the transaction from the pending list
                    tr = trs.pop(0)
                    if len(trs) == 0:
                        del self.pending[bid]

                    # Finalize and send the transaction item
                    tr.b = b_uvm_item
                    self.logger.debug(str(tr))
                    self.tr_ap.write(tr)

            except QueueEmpty:
                pass


# ==============================================================================


class AxiReadMonitor(AxiChannelsMonitor):
    """
    AXI Read channels monitor
    """

    def build_phase(self):
        super().build_phase()

        bus = self.bfm_args["bus"]
        args = self.bfm_args.copy()

        # Create monitors, connect them to relevant buses
        args["bus"] = bus.read.ar
        self.ar_mon = AxiARMonitor(**args)

        args["bus"] = bus.read.r
        self.r_mon = AxiRMonitor(**args)

        self.ar_ap = uvm_analysis_port("ar_ap", self)  # AR
        self.r_ap = uvm_analysis_port("r_ap", self)  # R

    def channel_monitors(self):
        return (self.ar_mon, self.r_mon)

    def request(self, tr):
        return tr.ar

    async def run_phase(self):
        self.clear_state()
        cocotb.start_soon(self.reset_watcher())

        while True:

            # Wait for any monitor to receive something
            await First(self.ar_mon.active_event.wait(), self.r_mon.active_event.wait())

            # Get timestamp. FIXME: This may be off from the actual item
            # reported by a cocotbext-axi monitor
            timestamp = get_sim_time(units="ps")

            # Got AR
            try:
                ar_item = self.ar_mon.recv_nowait()
                self.logger.debug(str(ar_item))

                ar_uvm_item = AxiARItem(ar_item, timestamp)
                self.ar_ap.write(ar_uvm_item)

                # Create a new pending transaction
                tr = AxiReadTransaction()
                tr.ar = ar_uvm_item

                # Store the transaction
                arid = int(ar_item.arid)
                if arid not in self.pending:
                    self.pending[arid] = []

                self.pending[arid].append(tr)

            except QueueEmpty:
                pass

            # Got R
            try:
                r_item = self.r_mon.recv_nowait()
                self.logger.debug(str(r_item))

                r_uvm_item = AxiRItem(r_item, timestamp)
                self.r_ap.write(r_uvm_item)

                # Find pending transaction
                rid = int(r_item.rid)
                trs = self.pending.get(rid, None)
                if not trs:
                    self.report_anomaly("orphan", f"No pending transaction for RID {r_item.rid}")

                else:

                    # Append response item
                    tr = trs[0]
                    tr.r.append(r_uvm_item)

                    # Last item, finalize the transaction
                    if r_item.rlast == 1:

                        # Remove the transaction from the pending list
                        trs.pop(0)
                        if len(trs) == 0:
                            del self.pending[rid]

                        # Send the transaction item
                        self.logger.debug(str(tr))
                        self.tr_ap.write(tr)

            except QueueEmpty:
                pass


# ==============================================================================


class AxiMonitor(uvm_monitor, uvm_export_base):
    """
    AXI bus monitor
    """

    def __init__(self, *args, **kwargs):
        self.bfm_args = kwargs.pop("bfm_args")
        self.expect_faults = kwargs.pop("expect_faults", False)
        super().__init__(*args, **kwargs)

    def build_phase(self):

        # Create monitors
        self.wr_mon = AxiWriteMonitor(
            "WriteMonitor", self, bfm_args=self.bfm_args, expect_faults=self.expect_faults
        )
        self.rd_mon = AxiReadMonitor(
            "ReadMonitor", self, bfm_args=self.bfm_args, expect_faults=self.expect_faults
        )

        # Create ports
        self.aw_ap = uvm_analysis_port("aw_ap", self)  # AW
        self.w_ap = uvm_analysis_port("w_ap", self)  # W
        self.b_ap = uvm_analysis_port("b_ap", self)  # B
        self.ar_ap = uvm_analysis_port("ar_ap", self)  # AR
        self.r_ap = uvm_analysis_port("r_ap", self)  # R
        self.tr_ap = uvm_analysis_port("tr_ap", self)  # Transactions
        self.anomaly_ap = uvm_analysis_port("anomaly_ap", self)  # Anomalies

    def connect_phase(self):

        # Passthru AXI channels
        self.wr_mon.aw_ap.connect(self.aw_ap)
        self.wr_mon.w_ap.connect(self.w_ap)
        self.wr_mon.b_ap.connect(self.b_ap)

        self.rd_mon.ar_ap.connect(self.ar_ap)
        self.rd_mon.r_ap.connect(self.r_ap)

        # Passthru anomalies
        self.wr_mon.anomaly_ap.connect(self.anomaly_ap)
        self.rd_mon.anomaly_ap.connect(self.anomaly_ap)

        # Connect transaction ports of both monitors to self
        self.wr_mon.tr_ap.connect(self)
        self.rd_mon.tr_ap.connect(self)

    def write(self, item):

        # Send incoming write or read transaction item to the transaction port
        self.tr_ap.write(item)

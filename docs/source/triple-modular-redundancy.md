# Triple Modular Redundancy (TMR)

This chapter describes the TMR feature of VeeR EL2 core.
When enabled, the top-level module instantiates 3 independent but synchronized VeeR cores along with majority voting, error detection and recovery logic.
Currently TMR is transparent from the software perspective, and its effects should only be limit to possible mcycle discrepancy.
Remainder of this chapter describes exactly how TMR implementation is configured and its inner workings.


```{note}
The following documentation describes planned TMR architecture and implementation which is subject to changes.
Also, at the moment the complete TMR functionality isn't implemented yet.
```

## Configuration

To enable the TMR feature pass the following options to the `veer.config` script:
```
-set=triple_modular_redundancy_enable=1
```

```{note}
Triple Modular Redundancy and Dual Core Lockstep configurations are mutually exclusive
```

## Architecture

Triple Modular Redundancy complex is a super set of the regular VeeR EL2 core.

:::{figure-md}
![tmr_mux.png](img/tmr_complex.png)

Block diagram of the TMR complex
:::

The TMR complex contains:
* 3 VeeR EL2 cores with memory translation and without integrated PIC
* common PIC for all the cores in the complex
* PIC TMR - interface voter that handles PIC and external interrupt buses
* IC TMR - interface voter that handles Instruction Cache bus
* Clock distribution module - gates and distributes clocks to the TMR complex logic and to the VeeR EL2 cores
* IO Adapter - handles selection between AXI and AHB external buses, it is not hardened
* AXI TMR - interface voter that handles IFU, LSU, SB and DMA AXI buses
* DCCM TMR - interface voter that handles DCCM bus
* ICCM TMR - interface voter that handles ICCM bus
* MISC TMR - interface voter which handles reset propagation, trace interface, timer/soft/NMI interrupts
* DMI/JTAG TMR - interface voter that handles JTAG bus, it also multiplexes between normal debug JTAG and failed core debug JTAG
* HALT/RUN TMR - interface voter that handles MPC and PMU buses, it is also used during recovery process
* Recovery FSM - handles system recovery in the TMR mode

## Boot configuration

VeeR in the TMR configuration allows for 3 modes of operation:
* no redundancy single core
* 0-delay dual core lockstep
* triple modular redundancy

To allow for boot time configuration special multiplexer are added before TMR voters.
:::{figure-md}
![tmr_mux.png](img/tmr_mux.png)

Block diagram of TMR multiplexing
:::

The operating mode is selected via the three multi-bit boolean signals:
* `core_active_0`
* `core_active_1`
* `core_active_2`

These signals control which cores will be brought from reset and have active clock tree.
They are internally latched in the TMR registers, and refreshed each cycle after reset is released.
TMR is used to guarantee that configuration bits are more resilient to the radiation and interference.
Following table describes which core, mode and mux configuration is active based on the `core_active_x` signals.

:::{list-table} Execution Mode
* - **core_active_0**
  - **core_active_1**
  - **core_active_2**
  - **MUX 0 source**
  - **MUX 1 source**
  - **MUX 2 source**
  - **Operating Mode**
  - **Active Core(s)**
* - True
  - True
  - True
  - core 0
  - core 1
  - core 2
  - TMR
  - 0, 1, 2
* - True
  - True
  - False
  - core 0
  - core 1
  - core 2
  - 0-delay DCLS
  - 0, 1
* - True
  - False
  - True
  - core 0
  - core 1
  - core 2
  - 0-delay DCLS
  - 0, 2
* - False
  - True
  - True
  - core 0
  - core 1
  - core 2
  - 0-delay DCLS
  - 1, 2
* - True
  - False
  - False
  - core 0
  - core 0
  - core 2
  - Single core
  - 0
* - False
  - True
  - False
  - core 0
  - core 1
  - core 1
  - Single core
  - 1
* - False
  - False
  - True
  - core 2
  - core 1
  - core 2
  - Single core
  - 2
* - False
  - False
  - False
  - core 0
  - core 1
  - core 2
  - Invalid
  - None
:::

### TMR Configuration
In the TMR mode all cores are active.
TMR muxes are configured to pass interface directly from the adjacent core.
TMR voter is actively monitoring all cores comparing their values
It is capable of reporting single (non-fatal errors) and all-core disagreement (fatal error).
Recovery module is configured to perform its duty when CPU context allows for it.
System is in the highest redundancy mode.

### DCLS Configuration
In the DCLS mode 2 out of 3 cores are active.
TMR muxes are configured to pass interface directly from the adjacent core.
TMR voter input from the inactive core is marked as if it had previously failed TMR voting.
It is only capable of reporting all-core disagreement (fatal error).
Recovery module is configured to remain inactive and not respond to error signals.
System is in the downgraded redundancy mode, any failures will result in the fatal error being raised.

### Single Core Configuration
In the single core mode only 1 out of 3 cores is active.
TMR muxes are configured so that active core(i) is routed to I(i) and I((i + 1) % 3) TMR inputs.
Rest of the complex is configured the same way as in the DCLS mode.
System has no redundancy and failures will not be caught.

## Recovery process

All external buses are monitored using TMR voter and any discrepancy is reported to all voters and to the recovery FSM.
Once the recovery FSM receives error signal, it starts executing recovery procedure.
:::{figure-md}
![recovery_fsm_states.png](img/recovery_fsm_states.png)

Block diagram of the recovery FSM
:::

The procedure is divide into 15 steps grouped into 5 stages.
Stages are defined by flags, and these stages are:
* CPU halt and state retrieval - stops cores from executing new instructions, waits for in-flight instructions to finish, reads all registers and stores them
* CPU reset - synchronously resets all cores to clear their states, keeps cores in the halted state
* CPU state restore - loads cores' registers value based on the stored state
* CPU restart - send run request to cores starting code execution after reset
* Flag clear and wait for next error - clears external and internal flags, waits for recovery event

This division allows for stage repetition without any adverse effects.
Flags allow for FSM state recovery in case of a state corruption.
First 4 stages are handled by moving FSM state to the first step of a currently executed stage.
Last stage is handled differently as it clears flags instead of setting them.
This allows for FSM's state recovery to a specific step based on the flags' state.

### Reset handling

Additional reset signal that is generated during recovery creates metastability hazard, as cores' outputs can change unpredictably leading to timing violations.
In order to guarantee correct reset behaviour and to prevent possible metastability, all cores outputs are gated.
There are 2 possible gating options: latch, or multiplexer with tie off.

Configuration is selected based on the provided configuration arguments, and default is multiplexer with tie off.
To enable the latch based gating feature pass the following options to the `veer.config` script:
```
-set=triple_modular_redundancy_isolate_latch=1
```

### Halt timeout

The first recovery stage requests a halt from all cores and waits for the acknowledgement from every active core that is not marked as faulty.
The halt acknowledgement is also compared by the execution control voter, so a single core that does not acknowledge is outvoted, marked as faulty and recovered like any other faulty core.
The recovery stalls indefinitely when cores it awaits for never acknowledge, for example when:

* all three cores fail to acknowledge, so no voter detects a mismatch,
* two cores fail to acknowledge, so they outvote the acknowledging core, which gets marked as faulty instead,
* one core is already faulty and the voter's mismatch on the halt acknowledge marks the acknowledging core as faulty, leaving only the stalled core being watched.

The halt timeout bounds that wait.
When the FSM spends the configured number of cycles in the halt step without receiving all acknowledges, it takes one of two actions:

* Fatal error - `tmr_fatal` and `tmr_recovery_fault` are asserted, and the FSM stays in the halt step.
  A late acknowledgement does not resume the recovery. Only a hard reset via `rst_l` clears this state.
* Reset without recovery - state retrieval and state restoration are skipped.
  All active cores are synchronously reset and restarted from `rst_vec`, not from the stored PC, with the GPRs, CSRs and the MCPC state at their reset values.
  The fault flags are cleared as at the end of a regular recovery, and the FSM returns to idle. ICCM and DCCM contents are preserved.
  `tmr_fatal`, if already latched, stays asserted until `rst_l` is asserted.

The timeout is configured with the following `veer.config` options:

:::{list-table} Halt timeout configuration
:header-rows: 1
* - **Option**
  - **Values**
  - **Default**
  - **Description**
* - `tmr_halt_timeout_cycles`
  - 0, 3 to 2^32-1
  - 0
  - Number of cycles to wait for the halt acknowledgement. 0 disables the timeout and removes its logic
* - `tmr_halt_timeout_action`
  - 0, 1
  - 0
  - Action on timeout: 0: fatal error, 1: reset all cores without recovery
:::

For example, to enable a 1000-cycle timeout with reset without recovery::
```
-set=triple_modular_redundancy_enable=1 -set=tmr_halt_timeout_cycles=1000 -set=tmr_halt_timeout_action=1
```

The timeout counter is triplicated and majority-voted, and is `$clog2(tmr_halt_timeout_cycles + 1)` bits wide.
The FSM leaves the halt step only after the acknowledgements have been seen in two consecutive cycles, so values 1 and 2 are prohibited, as they always result in a timeout.
Set `tmr_halt_timeout_cycles` above the worst-case halt latency of the cores plus DMA port drain time.

## Low level implementation
### Majority voting

Outgoing interface signals of the three VeeR cores are passes to majority voter modules.
The voter module implements majority voting for an N-bit signal value given three inputs.
The block diagram of the module is shown below:

:::{figure-md}
![tmr_voter.png](img/tmr_voter.png)

Block diagram of the voter module
:::

The module implements majority voting among its three data inputs.
There's also the fault detection feature for each input.
Faults are detected by bitwise comparison of each data input with the output voted consensus.
Each of the three data inputs is associated with an enable input.

### Majority voting for AXI bus interfaces

The TMR AXI interface is used to interface the triple core complex to the system bus.
In the design, there's one TMR AXI interface per VeeR AXI interface.
This includes:

 - IFU
 - LSU
 - DMA (external access to ICCM/DCCM)
 - SB (debugging side bus)

There are two types of the interface: for AXI manager and subordinate.

#### Bus channel voter

The block diagram below shows a generalized structure for a bus channel voter.
The same structure is used for all AXI manager and subordinate channels.

:::{figure-md}
![bus_channel_voter.png](img/bus_channel_voter.png)

Block diagram of TMR bus channel voter
:::

The module consists of separate majority voting modules for each multi-bit bus signal (and including `valid` or `ready`)

Critical (unrecoverable) faults detected by the voters are logically OR-ed together and used to gate the handshake signal.
This forms a fast combinational-only path that prevents spurious / faulty transactions from being issued / acknowledged by the TMR core complex.

Detected individual core faults are also OR-ed together and with an external fault input but instead of used for gating, they drive flip-flops that store their state.
Outputs of the flip-flops drive enable inputs of the voters.
Its the responsibility of each voter to indicate a critical failure if input state cannot be derived from all of its enabled inputs.
The outputs are also exposed to the outside of the module.

#### TMR AXI manager interface

The high-level block diagram of the interface is shown in the block diagram:
:::{figure-md}
![axi_m_tmr_interface](img/axi_m_tmr_interface.png)

Block diagram of TMR AXI manager interface
:::

The module consists of 5 AXI manager channel modules.
The structure of a channel module is specific to each channel but in general conforms to a bus channel voter.

In this module all fault outpus from all channel modules are OR-ed together and then connected to them back through external fault inputs.
This closes a loop around flip-fliops in bus voters making them immediately latch any fault, regardless of where it is reported.

There is no need to combinationaly gate each `valid`/`ready` handshake signal with aggregated critical fault detections from all channel modules.
This is beacause channel handshake is confined only to the channel.

#### TMR AXI subordinate interface

The high-level block diagram of the interface is shown in the block diagram:
:::{figure-md}
![axi_s_tmr_interface](img/axi_s_tmr_interface.png)

Block diagram of TMR AXI subordinate interface
:::

The module operates in the same way as the AXI manager interface.
All bus signals have reversed direction, voters differ as well as they operate only on signals driven by CPU cores.

#### AXI transaction completion

In case of a recoverable fault, an AXI transaction must be completed before the TMR complex can perform the recovery procedure.
For this purpose there are write and read AXI bus monitor modules.
Each of them is responsible for blocking recovery during pending transactions and blocking new transactions during pending recovery.
This prevents violating AXI bus protocol and allows the system to continue operation once recovery is done.

For unrecoverable (critical) faults, the AXI monitor module provides information whether the fault happened between or during a transaction.
In the former case, reset of only the TMR complex is required. In the latter, the whole system requires a reset.

### Majority voting for CCM and PIC interfaces

VeeR core uses three kinds of CCM (closely coupled memory):
 * ICCM
 * DCCM
 * I-Cache

There's also the PIC which is memory mapped and connected through a dedicated interface resembling one of a CCM block.

All of them are connected to the core via interfaces, where VeeR is the manager.

TMR adapters for these interfaces follows the same design pattern as single AXI channel interface.
Flow control signals are gated by critical fault detection combinational logic.

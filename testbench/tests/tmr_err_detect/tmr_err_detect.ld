/* SPDX-License-Identifier: Apache-2.0 */

OUTPUT_ARCH( "riscv" )
ENTRY(_start)

SECTIONS {
  . = 0xee000000;
  .text.nmi : { KEEP(*(.text.nmi*)) }
  . = 0x80000000;
  .text.init : { *(.text.init*) }
  .text : { *(.text*) }
  _end = .;
  .data :  { *(.*data) *(.rodata*) *(.sbss) }
  .bss : { *(.bss) }
  STACK = ALIGN(16) + 0x1000;
  . = 0xf0040000;
  dccm : { *(.dccm.persistent*)}
  . = 0xd0580000;
  .data.io . : { *(.data.io) }
  /* The following constants tell the testbench to do ICCM preload */
  . = 0xfffffff0;
  .iccm.ctl : { LONG(ADDR(.text.nmi)); LONG(ADDR(.text.nmi) + SIZEOF(.text.nmi)) }
  .data.ctl : AT(0xfffffff8) { LONG(0); LONG(0) }
}

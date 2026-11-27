#!/usr/bin/env bash
set -euo pipefail

make -f "$RV_ROOT/tools/Makefile" verilator TEST=hello_world
grep -F 'Hello World from VeeR EL2' console.log

renode_tmp=$(mktemp -d)
trap 'rm -rf -- "$renode_tmp"' EXIT

cat > "$renode_tmp/smoke.resc" <<EOF
mach create
machine LoadPlatformDescription "$RV_ROOT/tools/renode/veer.repl"
sysbus LoadELF "$PWD/hello_world.exe"
emulation RunFor "0.001"
python """
from System.IO import File
mailbox = monitor.Machine.SystemBus.ReadBytes(0xD0580000, 1)
File.WriteAllBytes("$renode_tmp/mailbox.bin", mailbox)
"""
quit
EOF

timeout 30s renode --disable-xwt --plain --console "$renode_tmp/smoke.resc" </dev/null

# The program writes 0xff to the testbench mailbox when it succeeds.
if ! printf '\xff' | cmp -s - "$renode_tmp/mailbox.bin"; then
    echo 'Renode smoke test failed. Expected 0xff in the testbench mailbox.' >&2
    exit 1
fi

spike --help > /dev/null

openocd -c 'adapter list' -c 'shutdown' 2>&1 | grep -F remote_bitbang

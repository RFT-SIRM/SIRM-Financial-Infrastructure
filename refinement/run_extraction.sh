#!/usr/bin/env bash
# Extracts rust/sirm-keys-core to Lean with Charon and Aeneas (needs a built Aeneas checkout).
set -euo pipefail
: "${AENEAS_DIR:?set AENEAS_DIR to a built Aeneas checkout}"
root="$(cd "$(dirname "$0")/.." && pwd)"
out="$root/refinement/generated"
mkdir -p "$out"
cd "$root/rust/sirm-keys-core"
charon_exe="${CHARON_EXE:-$AENEAS_DIR/charon/bin/charon}"
aeneas_exe="${AENEAS_EXE:-$AENEAS_DIR/bin/aeneas}"
"$charon_exe" cargo --preset=aeneas --dest-file "$out/sirm_keys_core.llbc"
"$aeneas_exe" -backend lean "$out/sirm_keys_core.llbc" -dest "$out"
echo "Generated Lean files in $out"

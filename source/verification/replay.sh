#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
BIN=${1:?Pass the absolute directory containing the Lean 4.19.0 executable}
JOBS=${2:-2}
export LEAN_NUM_THREADS=1
cd lean
export LEAN_PATH="$PWD"
"$BIN/lean" --version
python3 -I check_source.py .
python3 -I ../checks/check_pins.py
python3 -I ../checks/mutation.py
python3 -I verify_all.py "$BIN" "$JOBS"
python3 -I verify_extension.py "$BIN" "$JOBS"
"$BIN/lean" -DwarningAsError=true ../checks/CountControl.lean
"$BIN/lean" -DwarningAsError=true ../checks/Minimum007.lean
python3 -I ../checks/negative.py "$BIN/lean"
echo 'RELEASE REPLAY PASS'

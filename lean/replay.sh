#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
# No prebuilt project artifacts are loaded. Use only the specified Lean distribution.
run="$(mktemp -d)"
trap 'rm -rf "$run"' EXIT
export LEAN_PATH="$run"
unset LEAN_SRC_PATH
for m in Bounds Merge Grow Forest Centre Metric Sharp Result; do
    printf 'Checking %s.lean\n' "$m"
    lean -DwarningAsError=true -o "$run/$m.olean" "$m.lean"
done
if [[ "${1:-}" == --fresh ]]; then
    leanchecker -v --fresh Result
    printf 'Fresh kernel replay completed.\n'
else
    export LEAN_NUM_THREADS=2
    leanchecker -v Bounds Merge Grow Forest Centre Metric Sharp Result
    printf 'All eight project modules replayed successfully.\n'
fi

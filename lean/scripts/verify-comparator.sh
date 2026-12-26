#!/usr/bin/env bash
# Replay the comparator theorems with Lean's kernel and the toolchain's
# independent kernels (NanoDa and con-ron), using Lake's sandbox.
# Usage: scripts/verify-comparator.sh [GROUP ...] (default: all groups in the manifest)
set -euo pipefail
cd "$(dirname "$0")/.."

for command in bwrap lake lean python3; do
  command -v "$command" >/dev/null 2>&1 || { echo "error: $command is required" >&2; exit 1; }
done
prefix=$(lean --print-prefix)
for tool in leanexport nanoda_bin con-ron; do
  [ -x "$prefix/bin/$tool" ] || { echo "error: the toolchain does not contain $tool" >&2; exit 1; }
done

configs=$(mktemp -d)
trap 'rm -rf "$configs"' EXIT
python3 scripts/check-sources.py --prepare-comparators "$configs" "$prefix" "$@"
mapfile -t groups < "$configs/groups"
for key in "${groups[@]}"; do
  echo "== Comparator/$key"
  lake comparator --config "$configs/$key.json"
done

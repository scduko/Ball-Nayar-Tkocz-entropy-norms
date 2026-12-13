#!/usr/bin/env bash
# Kernel replay of every module of the project, one process per module.
# Run from the repository root after `lake build`. Exit status 0 means every module passed.
#
# Running each module separately avoids the intermittent multi-module replay crash in Lean v4.36.0.
set -u
mods=$( (echo BNT; find BNT -name '*.lean' | sed 's/\.lean$//; s#/#.#g') | LC_ALL=C sort)
n=0
failed=0
for m in $mods; do
  n=$((n + 1))
  if ! REPLAY_MODULE="$m" lake env lean scripts/ReplayOne.lean > /dev/null; then
    echo "FAILED $m"
    failed=$((failed + 1))
  fi
done
echo "modules=$n failed=$failed"
[ "$failed" -eq 0 ]

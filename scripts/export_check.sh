#!/usr/bin/env bash
# Independent check of the theorems in scripts/targets.txt with an external type checker.
#
# Exports the targets and everything they depend on with `leanexport`, then checks the export
# with `nanoda_bin`, which fails on any axiom other than propext, Classical.choice and
# Quot.sound. Both programs must be available through `lake env` (they are not part of every Lean installation).
# Run from the repository root after `lake build`. Output goes to .lake/build/export/.
set -eu
out="$PWD/.lake/build/export"
mkdir -p "$out"
# shellcheck disable=SC2046
lake env leanexport BNT -- $(grep -v '^#' scripts/targets.txt) > "$out/targets.ndjson"
cat > "$out/nanoda.json" <<JSON
{
    "export_file_path": "$out/targets.ndjson",
    "use_stdin": false,
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "unpermitted_axiom_hard_error": true,
    "nat_extension": true,
    "string_extension": true,
    "pp_declars": ["BNT.bnt_conjecture"],
    "pp_to_stdout": true,
    "print_success_message": true
}
JSON
lake env nanoda_bin "$out/nanoda.json"

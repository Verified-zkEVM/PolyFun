#!/usr/bin/env bash

# Execute falsifiable fixtures for the kernel-level axiom sweep.

set -euo pipefail

REPO_ROOT="$(git rev-parse --show-toplevel)"
cd "$REPO_ROOT"

FIXTURE_TMP="$(mktemp -d "${TMPDIR:-/tmp}/polyfun-axiomsweep.XXXXXX")"
trap 'rm -rf -- "$FIXTURE_TMP"' EXIT

expect_status() {
  local expected="$1"
  local label="$2"
  shift 2
  local log="$FIXTURE_TMP/${label}.log"
  local actual=0
  "$@" >"$log" 2>&1 || actual=$?
  if [[ "$actual" -ne "$expected" ]]; then
    echo "ERROR: $label returned $actual; expected $expected" >&2
    sed -n '1,160p' "$log" >&2
    return 1
  fi
}

CLEAN_REPORT="$FIXTURE_TMP/clean.json"
TAINTED_REPORT="$FIXTURE_TMP/tainted.json"
TAINTED_REPORT_2="$FIXTURE_TMP/tainted-2.json"
UNIMPORTED_REPORT="$FIXTURE_TMP/unimported.json"

lake build PolyFunAxiomSweepTestFixtures
lake exe polyfun-axiomsweep --root PolyFunAxiomSweepTestFixtures.Clean --out "$CLEAN_REPORT"
lake exe polyfun-axiomsweep --root PolyFunAxiomSweepTestFixtures.Tainted --out "$TAINTED_REPORT"
lake exe polyfun-axiomsweep --root PolyFunAxiomSweepTestFixtures.Tainted --out "$TAINTED_REPORT_2"
lake exe polyfun-axiomsweep --root PolyFunAxiomSweepTestFixtures.Unimported --out "$UNIMPORTED_REPORT"

cmp "$TAINTED_REPORT" "$TAINTED_REPORT_2"

uv run --no-project --python 3.12 python - "$CLEAN_REPORT" "$TAINTED_REPORT" "$UNIMPORTED_REPORT" <<'PY'
import json
import sys

clean_path, tainted_path, unimported_path = sys.argv[1:]

with open(clean_path, encoding="utf-8") as stream:
    clean = json.load(stream)
with open(tainted_path, encoding="utf-8") as stream:
    tainted = json.load(stream)
with open(unimported_path, encoding="utf-8") as stream:
    unimported = json.load(stream)

clean_entries = {entry["name"]: entry for entry in clean["declarations"]}
tainted_entries = {entry["name"]: entry for entry in tainted["declarations"]}
unimported_entries = {entry["name"]: entry for entry in unimported["declarations"]}

assert clean_entries
assert all(not entry["axioms"] for entry in clean_entries.values())

prefix = "PolyFunAxiomSweepTestFixtures.Tainted."
direct = tainted_entries[prefix + "directSorry"]["axioms"]
transitive = tainted_entries[prefix + "transitiveSorry"]["axioms"]
assert "sorryAx" in direct
assert "sorryAx" in transitive
graph = {entry["name"]: entry for entry in tainted["sorryGraph"]}
assert clean["sorryGraph"] == []
assert graph[prefix + "directSorry"]["direct"]
assert not graph[prefix + "transitiveSorry"]["direct"]
assert prefix + "directSorry" in graph[prefix + "transitiveSorry"]["dependencies"]
assert graph[prefix + "directSorry"]["type"]
assert all(dep in graph for entry in graph.values() for dep in entry["dependencies"])

axiom_in_type = tainted_entries[prefix + "axiomInType"]["axioms"]
assert prefix + "typeIndex" in axiom_in_type

mutual_right = tainted_entries[prefix + "MutualRight"]["axioms"]
assert prefix + "mutualAxiom" in mutual_right

all_axioms = {
    axiom
    for entry in tainted_entries.values()
    for axiom in entry["axioms"]
}
generated = prefix + "Generated._native.native_decide"
generated_raw = generated + ".ax_12_34"
assert generated in all_axioms
assert generated_raw not in all_axioms
assert prefix + "Collision._native.native_decide.ax_12_extra" in all_axioms
assert prefix + "Collision._native.native_decide.ax_x_34" in all_axioms
assert prefix + "Collision._native.native_decide.ax_12_34.extra" in all_axioms

hidden = "PolyFunAxiomSweepTestFixtures.Unimported.hiddenSorry"
assert hidden not in tainted_entries
assert hidden in unimported_entries
assert "sorryAx" in unimported_entries[hidden]["axioms"]
PY

expect_status 0 clean-check \
  lake exe polyfun-axiomsweep --root PolyFunAxiomSweepTestFixtures.Clean --check
expect_status 1 tainted-check \
  lake exe polyfun-axiomsweep --root PolyFunAxiomSweepTestFixtures.Tainted --check

# The baseline flags are gone: no file can allowlist taint.
expect_status 2 retired-baseline-flag \
  lake exe polyfun-axiomsweep --root PolyFunAxiomSweepTestFixtures.Tainted --check --baseline x.json
expect_status 2 retired-update-flag \
  lake exe polyfun-axiomsweep --root PolyFunAxiomSweepTestFixtures.Clean --update-baseline

expect_status 2 missing-root \
  lake exe polyfun-axiomsweep --root NoSuchModule --check
expect_status 2 unwritable-report \
  lake exe polyfun-axiomsweep --root PolyFunAxiomSweepTestFixtures.Clean \
    --out "$FIXTURE_TMP/no-such-dir/report.json"
grep -q 'MutualRight' "$FIXTURE_TMP/tainted-check.log"
grep -q 'directSorry' "$FIXTURE_TMP/tainted-check.log"

echo "✓ Axiom sweep executable fixture matrix passed."

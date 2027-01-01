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

# expect_log LABEL GREP_ARGS...: the log of `expect_status` run LABEL matches.
expect_log() {
  local log="$FIXTURE_TMP/${1}.log"
  shift
  if ! grep -q "$@" "$log"; then
    echo "ERROR: $(basename "$log") does not match: $*" >&2
    sed -n '1,160p' "$log" >&2
    return 1
  fi
}

# expect_warnings LABEL WARNING...: the log of `expect_status` run LABEL holds exactly these
# warnings, once each. The fixtures' deliberate `sorry` warnings are checked here rather than
# printed, so a warning in the output of this script is always a regression.
expect_warnings() {
  local log="$FIXTURE_TMP/${1}.log"
  shift
  local expected="" actual
  if (($#)); then
    expected="$(printf 'warning: %s\n' "$@" | LC_ALL=C sort)"
  fi
  actual="$(LC_ALL=C sed -n '/^warning: /p' "$log" | LC_ALL=C sort)" || return 1
  if [[ "$actual" != "$expected" ]]; then
    echo "ERROR: the warnings in $(basename "$log") differ from the expected ones" >&2
    diff <(printf '%s\n' "$expected") <(printf '%s\n' "$actual") >&2 || true
    return 1
  fi
}

CLEAN_REPORT="$FIXTURE_TMP/clean.json"
TAINTED_REPORT="$FIXTURE_TMP/tainted.json"
TAINTED_REPORT_2="$FIXTURE_TMP/tainted-2.json"
UNIMPORTED_REPORT="$FIXTURE_TMP/unimported.json"

expect_status 0 fixture-build lake build PolyFunAxiomSweepTestFixtures
expect_warnings fixture-build \
  "scripts/PolyFunAxiomSweepTestFixtures/Tainted/DirectSorry.lean:14:7: declaration uses \`sorry\`" \
  "scripts/PolyFunAxiomSweepTestFixtures/Unimported.lean:14:7: declaration uses \`sorry\`"
lake exe polyfun-axiomsweep --root PolyFunAxiomSweepTestFixtures.Clean --out "$CLEAN_REPORT"
lake exe polyfun-axiomsweep --root PolyFunAxiomSweepTestFixtures.Tainted --out "$TAINTED_REPORT"
lake exe polyfun-axiomsweep --root PolyFunAxiomSweepTestFixtures.Tainted --out "$TAINTED_REPORT_2"
lake exe polyfun-axiomsweep --root PolyFunAxiomSweepTestFixtures.Unimported --out "$UNIMPORTED_REPORT"

cmp "$TAINTED_REPORT" "$TAINTED_REPORT_2"

lake exe polyfun-axiomsweep --root PolyFunAxiomSweepTestFixtures.Clean \
  --declarations "$FIXTURE_TMP/declarations.json"

uv run --no-project --python 3.12 python - "$CLEAN_REPORT" "$TAINTED_REPORT" "$UNIMPORTED_REPORT" <<'PY'
import json
from pathlib import Path
import sys

clean_path, tainted_path, unimported_path = sys.argv[1:]

with open(clean_path, encoding="utf-8") as stream:
    clean = json.load(stream)
with open(tainted_path, encoding="utf-8") as stream:
    tainted = json.load(stream)
with open(unimported_path, encoding="utf-8") as stream:
    unimported = json.load(stream)

with open(Path(clean_path).with_name("declarations.json"), encoding="utf-8") as stream:
    inventory = json.load(stream)
base = inventory["PolyFunAxiomSweepTestFixtures.Clean.base"]
assert base["signature"].endswith("base : Nat") and base["kind"] == "def"
assert base["body"] is not None and not base["private"] and not base["axioms"]

clean_entries = {entry["name"]: entry for entry in clean["declarations"]}
tainted_entries = {entry["name"]: entry for entry in tainted["declarations"]}
unimported_entries = {entry["name"]: entry for entry in unimported["declarations"]}

assert clean_entries
assert clean["buildCurrent"] is True and tainted["buildCurrent"] is True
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
expect_log tainted-check 'MutualRight'
expect_log tainted-check 'directSorry'
expect_log missing-root 'NoSuchModule'

# Out-of-date build output. These cases edit sources and leave builds incomplete, so they run in
# a core-only Lake package under the temporary directory, never in the tracked fixture library.
# Each stale case follows a sweep of current output, so its status 3 comes from the edit between.
SWEEP="$(lake query -q polyfun-axiomsweep)"
STALE_PKG="$FIXTURE_TMP/stale-package"
mkdir -p "$STALE_PKG/Stale"
cp lean-toolchain "$STALE_PKG/"
cat >"$STALE_PKG/lakefile.toml" <<'EOF'
name = "stale"
defaultTargets = ["Stale"]

[[lean_lib]]
name = "Stale"
EOF
in_stale_package() { (cd "$STALE_PKG" && "$@"); }
sweep_stale() { in_stale_package lake env "$SWEEP" --root Stale "$@"; }
write_tactic() {
  printf 'module\n\npublic section\n\nmacro "my_tac" : tactic => `(tactic| %s)\n' "$1" \
    >"$STALE_PKG/Stale/Tac.lean"
}
write_root() {
  printf 'module\n\npublic import Stale.Tac\n%s\npublic section\n\n%s\n' "$1" \
    'theorem StaleFixture.viaTactic : 1 = 1 := by my_tac' >"$STALE_PKG/Stale.lean"
}
write_tactic rfl
write_root ""
expect_status 0 stale-build-fresh in_stale_package lake build
expect_warnings stale-build-fresh
expect_status 0 stale-fresh-check sweep_stale --check

# The root's source is unchanged while an import is rebuilt: the tactic it uses now expands to
# `sorry`. The root's old `.olean` still holds the `rfl` proof, so the stale run counts no taint.
write_tactic sorry
in_stale_package lake build +Stale.Tac
expect_status 3 stale-import-check sweep_stale --check --out "$FIXTURE_TMP/stale-import.json"
expect_log stale-import-check 'build output of the roots is out of date'
expect_log stale-import-check -x -- '- Stale'
expect_log stale-import-check -x '  sorryAx-tainted: 0'
expect_status 0 stale-build-sorry in_stale_package lake build
expect_warnings stale-build-sorry "Stale.lean:7:8: declaration uses \`sorry\`"
expect_status 1 stale-import-rebuilt-check sweep_stale --check
expect_log stale-import-rebuilt-check -x '  StaleFixture.viaTactic'

# Out-of-date output is reported as such even when it is tainted, with its taint still listed.
write_tactic rfl
in_stale_package lake build +Stale.Tac
expect_status 3 stale-tainted-check sweep_stale --check
expect_log stale-tainted-check -x '  StaleFixture.viaTactic'

# A failed build keeps the last successful `.olean` of every module it skips. The root comes to
# import a module with a `sorry` whose build fails, and its old `.olean` lacks that import, so
# the stale run counts no taint. Lake names the new import as the module it would build.
expect_status 0 stale-build-restored in_stale_package lake build
expect_warnings stale-build-restored
expect_status 0 stale-rebuilt-fresh-check sweep_stale --check
cat >"$STALE_PKG/Stale/Broken.lean" <<'EOF'
module

public section

opaque StaleFixture.hidden : Nat := sorryAx Nat true

def StaleFixture.broken : Nat := "not a number"
EOF
write_root "public import Stale.Broken"
if in_stale_package lake build >"$FIXTURE_TMP/stale-build.log" 2>&1; then
  echo "ERROR: the stale-output fixture built; it must fail in Stale.Broken" >&2
  exit 1
fi
expect_log stale-build 'Stale/Broken.lean'
expect_status 0 stale-summary sweep_stale --out "$FIXTURE_TMP/stale-summary.json"
expect_log stale-summary -x -- '- Stale.Broken'
expect_log stale-summary -x '  sorryAx-tainted: 0'
expect_status 3 stale-inventory sweep_stale --declarations "$FIXTURE_TMP/stale-declarations.json"
test ! -e "$FIXTURE_TMP/stale-declarations.json"
expect_status 3 stale-check sweep_stale --check
expect_log stale-check -x -- '- Stale.Broken'
uv run --no-project --python 3.12 python - \
  "$FIXTURE_TMP/stale-import.json" "$FIXTURE_TMP/stale-summary.json" <<'PY'
import json
import sys

for path in sys.argv[1:]:
    with open(path, encoding="utf-8") as stream:
        assert json.load(stream)["buildCurrent"] is False, path
PY

# Writing back the source text of the last successful build makes its `.olean` current again,
# although the file is now newer: Lake compares content, not modification times.
write_root ""
expect_status 0 stale-restored-check sweep_stale --check

# A check that cannot run is an error, not a pass.
expect_status 2 stale-no-lake in_stale_package lake env env -u LAKE "$SWEEP" --root Stale --check
expect_log stale-no-lake 'LAKE is not set'
expect_status 2 stale-failing-lake \
  in_stale_package lake env env LAKE=false "$SWEEP" --root Stale --check
expect_log stale-failing-lake 'exited with status 1'

echo "✓ Axiom sweep executable fixture matrix passed."

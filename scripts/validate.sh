#!/usr/bin/env bash

# Recommended convenience wrapper for routine local validation in PolyFun.

set -euo pipefail

REPO_ROOT="$(git rev-parse --show-toplevel)"
cd "$REPO_ROOT"

run_lint=0
run_test=0
run_axioms=0

usage() {
  cat <<'EOF'
Usage: ./scripts/validate.sh [--lint] [--test] [--axioms]

Default checks:
  - lake build PolyFun ToCslib ComplexityBackends PolyFunExamples +PolyFunParliamentMain --wfail
  - ./scripts/check-modules.sh
  - uv run --no-project --python 3.12 python ./scripts/check-kernel-bypass.py
  - ./scripts/check-imports.sh
  - uv run --no-project --python 3.12 python ./scripts/check-docs-integrity.py
  - uv run --no-project --python 3.12 python ./scripts/check-comment-fences.py

Optional checks:
  --lint    Run environment and text-style linters over production, tutorials, and case studies
  --test    Build regressions, run CLI/filesystem tests, and build both separate consumers
  --axioms  Test and enforce the whole-library sweeps: zero axiom/sorry debt and the
            load-time-enumeration baseline
EOF
}

for arg in "$@"; do
  case "$arg" in
    --lint)
      run_lint=1
      ;;
    --test)
      run_test=1
      ;;
    --axioms)
      run_axioms=1
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERROR: Unknown flag: $arg" >&2
      usage >&2
      exit 1
      ;;
  esac
done

echo "# Building project"
lake build PolyFun ToCslib ComplexityBackends PolyFunExamples +PolyFunParliamentMain --wfail

echo ""
echo "# Checking module scopes"
./scripts/check-modules.sh

echo ""
echo "# Checking for kernel-check bypasses"
uv run --no-project --python 3.12 python ./scripts/test-kernel-bypass.py
# The test checks that `kernel_rfl` checks its proof even with `debug.skipKernelTC` set.
uv run --no-project --python 3.12 python ./scripts/check-kernel-bypass.py \
  --allow PolyFunTest/Logic/KernelRfl.lean

echo ""
echo "# Checking umbrella imports"
./scripts/check-imports.sh

echo ""
echo "# Checking docs integrity"
uv run --no-project --python 3.12 python ./scripts/test-docs-integrity.py
uv run --no-project --python 3.12 python ./scripts/check-docs-integrity.py

echo ""
echo "# Checking comment fences"
./scripts/test-comment-fences.sh
uv run --no-project --python 3.12 python ./scripts/check-comment-fences.py

if (( run_lint )); then
  echo ""
  echo "# Running environment linters (runLinter, one process per lintDriverArgs root)"
  # One process per root, as in CI: a single `lake lint` keeps every root's imports alive and
  # reads each later root's oleans into memory instead of mapping them (docs/development/linting.md).
  lint_roots="$(uv run --no-project --python 3.12 python -c \
    "import tomllib; print('\n'.join(tomllib.load(open('lakefile.toml', 'rb'))['lintDriverArgs']))")"
  for root in $lint_roots; do
    lake exe runLinter "$root"
  done
  lake exe lint-style PolyFun ToCslib ComplexityBackends \
    Examples.Tutorials.Requests Examples.Tutorials.Machines Examples.Tutorials.IndexedPrograms \
    Examples.Tutorials.InteractionTrees Examples.Tutorials.ParallelReports \
    Examples.Tutorials.VersionedRequests Examples.Tutorials.UpdatePolicies \
    Examples.Tutorials.LazyRandomOracle \
    Examples.Tutorials.ReviewableWorkflows Examples.Tutorials.FairWorkQueues \
    Examples.Tutorials.BoundedController Examples.Tutorials.LazyLanguages Examples.Tutorials.SequentialGames \
    Examples.IO.Console Examples.IO.Storage \
    Examples.Tutorials.ScopedPrograms Examples.Tutorials.ScopedEffects \
    Examples.Tutorials.ScopedExecution Examples.Tutorials.ScopedFamily \
    Examples.Tutorials.ScopedDomains \
    Examples.Tutorials.ScopedVectors \
    Examples.Tutorials.TreeTensorTraversal Examples.Tutorials.TreeTensorScatter Examples.Tutorials.TreeTensorReshape Examples.Tutorials.TreeTensorEuclidean \
    Examples.Parliament PolyFunParliamentMain
fi

if (( run_test )); then
  echo ""
  echo "# Running test library (lake test)"
  lake build PolyFunTest --wfail --iofail
  lake test
  lake -d test/DocumentationConsumer build --wfail
  lake build polyfun-parliament --wfail
  uv run --no-project --python 3.12 python scripts/test-parliament-cli.py
  lake -d test/ParliamentConsumer build --wfail
fi

if (( run_axioms )); then
  echo ""
  echo "# Building whole-library sweep roots"
  lake build PolyFun ToCslib ComplexityBackends PolyFunExamples +PolyFunParliamentMain \
    PolyFunTest.IPFunctor.Scoped.Import.Toy PolyFunTest.IPFunctor.Scoped.Import.ToyImport \
    polyfun-initsweep --wfail

  # The axiom sweep and the init sweep account for the same tree, so they share one root list.
  SWEEP_ROOTS=(
    --root PolyFun --root ToCslib --root ComplexityBackends
    --root Examples.Tutorials.Requests --root Examples.Tutorials.Machines
    --root Examples.Tutorials.IndexedPrograms --root Examples.Tutorials.InteractionTrees
    --root Examples.Tutorials.ParallelReports --root Examples.Tutorials.VersionedRequests
    --root Examples.Tutorials.UpdatePolicies --root Examples.Tutorials.LazyRandomOracle
    --root Examples.Tutorials.ReviewableWorkflows --root Examples.Tutorials.FairWorkQueues
    --root Examples.Tutorials.BoundedController --root Examples.Tutorials.LazyLanguages
    --root Examples.Tutorials.SequentialGames
    --root Examples.Tutorials.ScopedPrograms --root Examples.Tutorials.ScopedEffects
    --root Examples.Tutorials.ScopedExecution --root Examples.Tutorials.ScopedFamily
    --root Examples.Tutorials.ScopedDomains
    --root Examples.Tutorials.ScopedVectors
    --root Examples.Tutorials.TreeTensorTraversal --root Examples.Tutorials.TreeTensorScatter
    --root Examples.Tutorials.TreeTensorReshape --root Examples.Tutorials.TreeTensorEuclidean
    --root Examples.IO.Console --root Examples.IO.Storage --root Examples.Parliament
    --root PolyFunTest.IPFunctor.Scoped.Import.Toy
    --root PolyFunTest.IPFunctor.Scoped.Import.ToyImport
    --root PolyFunParliamentMain
  )

  echo ""
  echo "# Testing the axiom sweep tool"
  ./scripts/test-axiomsweep.sh

  echo ""
  echo "# Enforcing zero axiom/sorry debt"
  lake exe polyfun-axiomsweep "${SWEEP_ROOTS[@]}" --check

  echo ""
  echo "# Testing the init sweep tool"
  ./scripts/test-initsweep.sh

  echo ""
  echo "# Enforcing the load-time-enumeration baseline"
  lake exe polyfun-initsweep "${SWEEP_ROOTS[@]}" --check
fi

echo ""
echo "All requested validation checks passed."

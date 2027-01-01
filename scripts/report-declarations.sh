#!/usr/bin/env bash
# Run at the end of the read-only build. Only main saves .lake/build in the CI cache.
set -euo pipefail

tool="$PWD/.lake/build/bin/polyfun-axiomsweep"
snapshot() {
  lake env "$tool" --root PolyFun --root ToCslib --declarations "$1"
}

cache=.lake/build/declarations-v1
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
if [[ $GITHUB_EVENT_NAME != pull_request ]]; then
  snapshot "$scratch/main.json"
  mkdir -p "$cache"
  # Invalidate the key first. A failed write must not pair an old key with new data.
  rm -f "$cache/tree"
  mv "$scratch/main.json" "$cache/inventory.json"
  git rev-parse 'HEAD^{tree}' > "$cache/tree"
  exit 0
fi

# The event can still name an older base after GitHub refreshes the test merge.
merge=$(git rev-parse HEAD)
base=$(git rev-parse HEAD^1)
report() {
  uv run --no-project --python 3.12 python scripts/declarations.py \
    "$1" "$2" "$RUNNER_TEMP/declarations" "$GITHUB_REPOSITORY" "$GITHUB_RUN_ID" \
    "$PR_NUMBER" "$base" "$HEAD_SHA" "$merge"
}
# Leave an explicit unavailable report even on a timeout or an incompatible base.
report - - > "$scratch/unavailable"
[[ $(git rev-parse HEAD^2) == "$HEAD_SHA" ]] || exit 1
if ! git diff --quiet "$base" HEAD -- lean-toolchain lake-manifest.json; then
  echo "The toolchain or manifest changed. Skipping the declaration comparison."
  cat "$scratch/unavailable" >> "$GITHUB_STEP_SUMMARY"
  exit 0
fi

before="$cache/inventory.json"
if [[ ! -s $before || ! -f $cache/tree || $(cat "$cache/tree") != "$(git rev-parse "$base^{tree}")" ]]; then
  # A stacked PR often targets a branch other than main. Build that exact base, sharing the
  # pinned packages and copying the compiled modules so Lake can reuse unchanged work.
  echo "Building the base inventory for $base"
  git worktree add --quiet --detach "$scratch/base" "$base"
  trap 'git worktree remove "$scratch/base"; rm -rf "$scratch"' EXIT
  before="$scratch/base.json"
  mkdir -p "$scratch/base/.lake"
  ln -s "$PWD/.lake/packages" "$scratch/base/.lake/packages"
  # Lake also checks the generated C files in ir. Without those, even an unchanged
  # module rebuilds. The per-machine setup files are optional and much larger.
  tar --exclude='*.setup.json' -cf - .lake/build/lib/lean .lake/build/ir | tar -xf - -C "$scratch/base"
  (
    cd "$scratch/base"
    lake build PolyFun ToCslib
    snapshot "$before"
  )
fi

snapshot "$scratch/merge.json"
report "$before" "$scratch/merge.json" >> "$GITHUB_STEP_SUMMARY"

# Validation

## Python tooling

Install [uv](https://docs.astral.sh/uv/getting-started/installation/) for
all repository Python entry points, including validation scripts and CI.
CI uses uv 0.13.6. The uv commands below select Python
3.12; uv downloads it if needed. Run them from the repository root.
These checks use only the standard library. `--no-project` runs them without
installing a Python package or creating a project environment.

## Full validation

Fetch precompiled dependencies on a fresh checkout, then run the full suite:

```bash
lake exe cache get
./scripts/validate.sh --lint --test --axioms
```

For routine local feedback, `./scripts/validate.sh` runs the required build,
module, import, and documentation checks. Add the flags when changing APIs,
proofs, examples, import boundaries, or validation infrastructure.

## What the wrapper checks

| Check | Scope |
|---|---|
| Default build | `PolyFun`, `ToCslib`, `PolyFunExamples`, and `+PolyFunParliamentMain`, with `--wfail` |
| Module policy | Module mode, explicit Interaction API, no production imports of examples/tests/executables, the textual core program-logic rules (`ToCslib` imports no `Std.WP`, `Std.Do`, or `Std.Tactic.Do` module, and only `PolyFunTest` calls `vcgen` or `mvcgen` or sets `experimental.vcgen`), PMF bridges (only a module `<M>/PMF.lean` beside a module `<M>.lean` directly imports Mathlib's probability mass functions, and only their `Basic` or `Monad` module), library layering (`ToCslib` imports neither `PolyFun` nor a backend, and `PolyFun` imports no backend), `import all` boundaries (tests may open backends, backends never open `PolyFun` or `ToCslib`, module canaries open nothing, no file opens an external library) |
| Kernel-check bypasses | No tracked `.lean` file sets `debug.skipKernelTC` (other than to `false`) or calls `addDeclWithoutChecking`, `addDeclCore` or `lean_add_decl`, outside comments; `PolyFunTest/Logic/KernelRfl.lean` is the one allowed file |
| Generated imports | Generated umbrellas match the tracked source tree |
| Documentation | Checker regressions, agent symlink, local paths and heading anchors, module docstrings, README excerpt synchronization |
| Comment fences | Fixture matrix, then a zero-baseline scan of every tracked and untracked-not-ignored `.lean` source: no block comment that begins its line may be followed by a declaration on the line where it ends |
| `--lint` | Batteries environment linters and Mathlib text-style checks over production and example libraries plus the executable entry point |
| `--test` | `PolyFunTest` with warnings and printed output fatal (`--wfail --iofail`), `lake test`, native CLI/filesystem tests, and both separate consumers |
| `--axioms` | Axiom-sweep fixture matrix and zero-debt check over production, tutorial, case-study, and executable module roots, and over the import machinery's fixture modules, whose declarations an importer adds |

The axiom sweep has no baseline or allowlist: `--check` fails on any `sorry`
or non-standard axiom. Do not introduce `sorry`, `admit`, or non-standard
axioms to finished work.

The sweep reads the `.olean` files of the last successful build. A failed build leaves
them in place for the modules it skipped, and an umbrella built before a new import
omits that import. Before importing the roots, the sweep therefore runs
`lake build --no-build` on them as module targets, with the Lake that `lake exe` sets in
`LAKE`. Lake applies its rebuild check to the roots and to every module they import.
When it would rebuild one, the sweep prints Lake's report and records `buildCurrent: false`,
and `--check` fails. Run `lake build` for the roots, fix any errors, and sweep again.
Lake runs in the current directory, so run the sweep from the workspace root.

The sweep cannot see a declaration that was added with `debug.skipKernelTC` set:
the kernel never checked it, and it depends on no axiom. Never set that option.
`scripts/check-kernel-bypass.py` rejects it and the kernel's unchecked entry points
in source text. VCVio and ArkLib run the same checker from their copy of PolyFun.
The import machinery overrides it for every declaration it adds
([importing typed syntax](../guides/ipfunctor.md#importing-typed-syntax)).

Downstream packages can run the pinned executable with one `--root MODULE` for each
production umbrella. With `--check`, exit status 1 identifies axiom or sorry debt.
Status 3 identifies out-of-date build output, as it does for `lake build --no-build`; the
taint counts of that run may be wrong. Status 2 identifies a command, import, or I/O error,
including a build-output check that cannot run. A successful check returns 0.

The report written with `lake exe polyfun-axiomsweep --out FILE` records in
`buildCurrent` whether Lake reported the build output of the roots up to date. It also
carries `sorryGraph`. It lists every declaration in the `sorryAx` closure, internal
auxiliaries included. Each entry gives the kind, the elaborated statement, whether
the declaration uses `sorryAx` directly, and its tainted kernel dependencies.
Downstream projects read the graph to trace inherited proof obligations. PolyFun's
own `--check` still rejects any such declaration.

## New or moved source files

Stage additions, deletions, and renames before generating the relevant umbrella:

```bash
git add PolyFun ToCslib
./scripts/update-lib.sh
./scripts/update-lib.sh ToCslib
./scripts/validate.sh --lint --test --axioms
```

The generator reads tracked paths and rejects untracked source files. Never
edit generated umbrellas by hand. Tutorial and test libraries use glob targets,
so they have no generated umbrella. The Parliament case study uses
`./scripts/update-lib.sh Examples.Parliament`. Add new tutorial modules to the explicit
environment-lint, text-lint, and axiom-sweep module lists in `lakefile.toml`,
`scripts/validate.sh`, and the text-lint workflow. See [generated files](generated-files.md).

## Focused commands

```bash
lake build PolyFunExamples --wfail
lake build PolyFunTest --wfail --iofail
lake test
lake -d test/DocumentationConsumer build --wfail
lake build polyfun-parliament --wfail
uv run --no-project --python 3.12 python scripts/test-parliament-cli.py
lake -d test/ParliamentConsumer build --wfail
lake exe runLinter PolyFun   # once for each root in lintDriverArgs
lake exe lint-style PolyFun ToCslib \
  Examples.Tutorials.Requests Examples.Tutorials.Machines Examples.Tutorials.IndexedPrograms \
  Examples.Tutorials.InteractionTrees \
  Examples.Parliament PolyFunParliamentMain
uv run --no-project --python 3.12 python ./scripts/test-docs-integrity.py
uv run --no-project --python 3.12 python ./scripts/check-docs-integrity.py
```

Build the relevant libraries before running environment linters, and run them
one root per process. Use `lake exe runLinter --trace <root>` to see which checks
actually run. `checkUnivs` runs during elaboration. Text-style linting is a
separate check. The test library is not a lint root. See [lint policy](linting.md).

The [documentation consumer](../../test/DocumentationConsumer/README.md) and
`test/ParliamentConsumer` depend on PolyFun as separate packages and use ordinary
imports. They share the root's dependency cache and pins. These separate packages catch missing public
equations that an internal `import all` test could conceal.

When changing the README example, update both its fenced block and the named
region in [Requests.lean](../../Examples/Tutorials/Requests.lean). The checker
compares imports plus the region body. `lake build PolyFunExamples` elaborates
the source and its result proofs.

## CI mapping

- [CI](../../.github/workflows/ci.yml): three parallel jobs, including
  merge-queue candidates:
  - `build` runs the wrapper with `--axioms`. Pull requests also get a
    [declaration report](#declaration-changes-on-pull-requests).
  - `Lint (environment linters)` builds the production and example libraries
    with `--wfail` and runs Batteries' `runLinter` once per `lintDriverArgs` root. It also
    fails on any [unused import](linting.md#commands-and-coverage).
  - `Test` builds `PolyFunTest` with `--wfail --iofail` and runs `lake test`,
    the CLI tests and both consumers.

  Every job restores two caches, each from the newest `main` entry for the same toolchain and
  manifest. One holds the dependencies. The other holds PolyFun's own `.lake/build`. Each job
  therefore rebuilds only what the checkout changed. Only `build` on `main` saves the caches. Before
  it saves, it also builds `PolyFunTest`, `polyfun-parliament` and Batteries' `runLinter`, which only
  the other jobs use. That build only fills the caches: the other jobs report its failures, and a
  failure in it still saves what did build. It saves the build cache on every run. It saves the
  dependency cache when the list of dependency build outputs changes: new pins, or a PolyFun import
  that first reaches a dependency module. New pins start the dependency cache empty, so the old pins'
  outputs do not accumulate in it. A newer push to `main` waits for the running job rather than
  cancelling its save. A nightly clean build of `main` skips the build cache, so nothing passes only
  because of it.
- [Import check](../../.github/workflows/check-imports.yml): generated imports.
- [Docs integrity](../../.github/workflows/docs-integrity.yml): checker tests,
  links, anchors, excerpts and module docs.
- [Text lint](../../.github/workflows/linting.yml): source style for production
  and tutorial libraries.
- [API docs](../../.github/workflows/docs.yml): generated source documentation
  published on pushes to `main`. Its Lean action builds the documented roots and
  leaves the tests and environment lint to CI. The CI lint job runs the linters
  with one root per process; [lint policy](linting.md#commands-and-coverage)
  explains why. One job builds the documentation and a site root page that
  redirects to it. A second job deploys the site and retries once after a
  minute, because GitHub sometimes lists a finished upload late. To rerun a
  failed deploy, use "Re-run failed jobs" within a day of the build, while its
  artifact exists. "Re-run all jobs" uploads a second artifact, which makes the
  deploy fail. Rerunning an older deploy after a newer one has succeeded puts
  the older site back.
- [Frontier](../../.github/workflows/frontier.yml): builds the nested `PolyFunFrontier`
  package on cslib-frontier's toolchain, checks its pins against cslib-frontier's
  (`PolyFunFrontier/scripts/check-pins.py`) and runs the axiom sweep over it. Every merge queue candidate runs the full check. On a PR, the job skips
  the build when only the root README, CONTRIBUTING, or Markdown under `docs/` changes.
- [Writing](../../.github/workflows/writing.yml): tests for the writing checker,
  and [writing suggestions](write-technical-prose.md#use-the-checker) for the
  changed prose and the PR description. The suggestions are warnings and do not
  fail the job.

To test a dependency change against a consumer, run **Downstream compatibility** from the
Actions tab on `main`. Select PolyFun to build stable VCVio and VCVioFrontier, or VCVio to
build ArkLib. Supply full commits for both repositories. The run records the pins it
resolved and builds each package in its own checkout. After a candidate failure, a fresh
job builds the same consumer with its original pins for comparison.

All required jobs must pass on the revision under review. Retargeted or
restacked PRs need fresh checks, including intermediate base branches. A
style-only result does not cover compilation or proof validation.

## Declaration changes on pull requests

The [CI build](../../.github/workflows/ci.yml) compares compiled declarations in `PolyFun`
and `ToCslib` against the first parent of the test merge. In a stack this is the PR's own
base. The build summary links to the source at both revisions. Download the
`declarations-<attempt>` artifact for the full lists in `report.md`.

The report starts with public signatures, additions, removals, attributes and moves.
It also tracks changes to reflexivity, definition bodies and axiom dependencies, including
`Classical.choice`. The attribute comparison covers declaration kind, instance priority,
simp membership, reducibility and noncomputability. Counts can overlap. Only declarations
with source locations enter the comparison. The private helpers section lists additions,
removals and changes in dependence on `Classical.choice`. The summary counts only public
declarations. A proof edit alone usually has no entry.

The report compares printed signatures and fingerprints of elaborated types. A change
in pretty printing can flag an unchanged type. A proof field can change a definition's
fingerprint even when both bodies are definitionally equal. Use the links to check the
declarations. These comparisons are advisory and do not decide compatibility.

The [report script](../../scripts/report-declarations.sh) reuses an inventory from the
build cache only for the exact base tree. On a cache miss it builds the two roots in a
temporary worktree at the base with the same pinned packages. It skips the comparison
when the toolchain or manifest changes. A missing baseline is reported as unavailable.
Merge queue builds skip the report.

After a successful CI run, the [publisher](../../.github/workflows/declaration-comment.yml)
runs from the default branch. It checks the live PR and verifies the base and head
against the two parents of its current test merge. The base SHA on the PR itself can
lag behind the merge. The publisher reads the JSON artifact as data and updates one
comment on new runs. It never checks out the PR. See GitHub's [secure use guidance](https://docs.github.com/en/actions/reference/security/secure-use).

For a local comparison, build each revision with the same pins and save a separate
inventory from each checkout. Use the same version of the sweep executable for both.

```bash
lake build PolyFun ToCslib polyfun-axiomsweep
lake exe polyfun-axiomsweep --root PolyFun --root ToCslib --declarations /tmp/inventory.json
```

The inventory requires up-to-date build output. Run the comparison and publisher
fixtures with `uv run --no-project --python 3.12 python scripts/test-declarations.py`.

## Toolchain updates

Lean, Mathlib and CSLib stay in sync. Update `lean-toolchain`, both consumers'
matching `lean-toolchain`, and both dependency pins in `lakefile.toml`, then
run `lake update` and the full suite. Keep the root manifest committed and
review the resolved versions. Consumer manifests are local artifacts that Lake regenerates.
Both consumers resolve into the root's package cache
(`packagesDir = "../../.lake/packages"`). Their ignored `lake-manifest.json` and
`.lake/` stay on disk between runs, so a stale consumer manifest checks the
root's packages out at its old revisions. A worktree whose `.lake/packages` is a
symlink passes the damage to the checkout it points at. Before validating a
toolchain or manifest change, run `rm -f test/*/lake-manifest.json` and
`rm -rf test/*/.lake`. If a build then fails inside a dependency, compare
`git -C .lake/packages/<pkg> rev-parse HEAD` with the root manifest's pin and
check the pin out (`git -C .lake/packages/<pkg> checkout --detach <rev>`) before
rebuilding. Never build the consumers on two toolchains against one cache.
Compatibility tests for existing deprecated APIs should assert their expected
diagnostics with strict `#guard_msgs` rather than suppressing warnings.

`PolyFunFrontier/` does not follow these pins: it uses cslib-frontier's toolchain and CSLib and
Mathlib commits, which `PolyFunFrontier/scripts/bump.sh` moves together. Build it in its own
worktree, since its build of PolyFun lands in the root's `.lake/build` on the other toolchain.

Pin a release candidate like a stable version, with its `-rcN` tag wherever
the version appears. When a change to `lean-toolchain` reaches `main`,
the [release-tag workflow](../../.github/workflows/release-tag.yml) creates the
matching PolyFun release tag.

Acknowledging an experimental feature with `set_option experimental.vcgen true`
is not a linter suppression. `PolyFunTest/Do/Algebra.lean` pins the warning that
`vcgen` prints without that option, so a change to its text fails the test.

## Scheduled kernel replay

Scheduled and manually dispatched CI builds run `lake env leanchecker --fresh PolyFun` after
validation. The checker imports the built library and replays its declarations and dependencies
in a fresh kernel environment. The Actions summary records the result and elapsed seconds.
The composite action in [kernel-replay](../../.github/actions/kernel-replay/action.yml) accepts
one built module name per line in its `roots` input.

For the machine library, dispatch the Frontier workflow with `replay_frontier` enabled.
The job runs `lake env leanchecker --fresh PolyFunFrontier` from the nested package.
The Actions summary records elapsed seconds, peak resident memory in KiB and the exit status.

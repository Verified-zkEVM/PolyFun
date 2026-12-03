# Linter setup and exception maintenance

## Commands and coverage

```bash
lake exe cache get
lake build PolyFun ToCslib ComplexityBackends PolyFunExamples PolyFunTest --wfail
lake exe runLinter --trace PolyFun   # once for each root in lintDriverArgs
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
  Examples.Parliament PolyFunParliamentMain
```

The convenience command `./scripts/validate.sh --lint --test --axioms` runs
production and tutorial builds with warnings fatal, environment and text-style
linting, the test library, and the integrity/axiom checks.

`PolyFun`, `ToCslib`, and `ComplexityBackends` are separate production roots. All must be named in
environment linting and standalone text linting. `PolyFunExamples` is the
additional tutorial library; its individual modules appear in `lintDriverArgs`
because it has no umbrella. The default target is only
`PolyFun`, so `lake exe lint-style` alone misses the auxiliary roots and tutorials. The style CI job
uses the upstream action for the default target and an explicit command for
the auxiliary roots. Update coverage when adding another production library.

The checks serve different purposes:

- Build-time linters include Mathlib's standard set and core's `checkUnivs`.
  `--wfail` makes their warnings fail the build.
- `handlerApply` (`PolyFun/Lint/HandlerApply.lean`) reports handlers built by the constructor that
  have no application lemma, an equation whose left side applies the handler to a position, or
  that are reducible. Tag a handler defined with `where toFun` with `@[simps]`; use
  `@[simps -isSimp]` when the equation competes with a preferred lemma, and state a `.run` form by
  hand when the handler's answers are written with their state applied. `PFunctor.Handler` imports
  the linter, so it runs on every root below that uses handlers.
- The environment linters use Batteries' runner over the production roots and tutorial modules
  listed in `lintDriverArgs`, one root per process (below). `--trace` shows which checks actually
  run.
- `lake exe lint-style` over the roots above uses Mathlib's source-text checks,
  including Unicode. Build-time checks do not cover every text-style rule.
- `lake shake --keep-implied --keep-prefix --keep-public PolyFun ToCslib ComplexityBackends`
  lists imports that contribute nothing to their module.
  - `--keep-public` keeps public imports, which importing modules may rely on.
  - `--keep-implied` keeps an import that another import already implies.
  - `--keep-prefix` prefers a parent module to a more specific submodule.

  CI runs it after the build, for at most two minutes, and never fails on it. The job summary
  lists up to 100 unused imports and says when there are more. A pull request gets a warning on
  each one in a file it changes, up to the 10 warnings that GitHub shows from one step. If shake
  fails, the summary says so and reports no imports. To keep an import, write
  `import X -- shake: keep`. With `--fix`, shake removes the listed imports and adds the imports
  it proposes in their place.

`PolyFunTest` is built with warnings fatal and excluded from production
environment linting. Its headers use the same standard checks as production. Run a fresh build before environment linting: the
[Batteries runner](https://github.com/leanprover-community/batteries/blob/4488d40d070b9700d4d5a6aa342f0d40c31b2a2d/scripts/runLinter.lean)
can reuse existing oleans. It imports each root independently at private
visibility, including private bodies and documentation.

Run one root per process, as `./scripts/validate.sh --lint` and CI do. In a single
process, as with `lake lint` over every root, each root's imports stay live for the
whole run. Every module's olean is mapped at a fixed address, so each later root
finds those addresses taken and reads its whole import closure into memory instead.
Memory then grows by roughly one closure per root, past what hosted runners and
most laptops have.

## Registration and upstream tools

Keep the upstream runner and standard linter set. A definition or Lake option
alone does not demonstrate that an environment linter is registered or runs.
For example, the
[cslib namespace linter at the recorded pin](https://github.com/leanprover/cslib/blob/98e395a701f2027a413ad24729e1a11a6c772eb4/Cslib/Foundations/Lint/Basic.lean)
lacks `@[env_linter]` and is outside this project's lint policy. It checks private
internal names instead of source names and can reject valid namespaces such as
`Id` and `LawfulMonad` when no nested namespace is registered. Namespace placement
remains part of API review; retiring the inactive exception list does not
represent fixes to those APIs. Recheck registration when dependency pins change;
the exact revisions are in `lake-manifest.json`.

Mathlib's `pythonStyle`, `checkInitImports`, and `allScriptsDocumented` options
are inactive by default in the pinned upstream configuration and absent from
`mathlibStandardSet`. We use those defaults: the Python runner expects Mathlib's
script layout, the import check inspects Mathlib's graph, and the script catalog
check is optional. Removing redundant overrides does not enable these checks.

Optional checks should be assessed against the library's intended API before
enforcement. Use upstream commands or temporary probes for those reviews.
Record findings in the PR and follow the
[repository script policy](../../CONTRIBUTING.md#repository-scripts) before
adding tooling to repeat an audit.

## Exception maintenance

Exception cleanup should address one category at a time. Test candidate
removals in an isolated worktree, rebuild, and rerun the relevant upstream
checks. Record retained reasons and any public API impact. Inspect both
`@[nolint]` annotations and JSON exceptions: either can hide a finding.

Declarations added by the [import machinery](../guides/ipfunctor.md#importing-typed-syntax)
can carry generated `@[nolint]` marks. A frontend names, for each declaration it generates, the
linters that skip it (`Elaborated.nolint`, `Elaborated.equationNolint`, `Extra.nolint` and
`ExtraTheorem.nolint`), and the driver adds the mark in the step that adds the declaration. Such
a mark has no source line to search for or to justify beside, so its justification lives in the
frontend: a frontend may mark only findings that hold by construction, such as a name the source
language dictates, and never a hand-written declaration. To audit the marks, read the frontend's
`nolint` fields and list the marks of the imported declarations, as the `#nolint` command of
[`ToyImport.lean`](../../PolyFunTest/IPFunctor/Scoped/Import/ToyImport.lean) does.

Do not run `lake lint -- --update` against the committed allowlist as an
unreviewed cleanup step. The recorded Batteries pin writes all current
failures and rewrites the shared file independently for each root. This can
introduce new exceptions and erase another root's entries.
[Batteries PR #1600](https://github.com/leanprover-community/batteries/pull/1600)
addresses pruning without admitting new failures or discarding another
root's entries. Check the runner at the installed pin before using update
mode, and review the combined result across roots.

[Mathlib text exceptions](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Tactic/Linter/TextBased.lean)
match the file and error payload, ignoring line numbers. One Unicode
file/character entry covers every occurrence in that file. Check for duplicate
entries and deleted paths. The style-exception file is kept empty; polynomial
composition uses the supported `∘ₗ` and `∘c` notation, scoped to `PFunctor`. See
[notation.md](../reference/notation.md) for operand order and the relation to book notation.

Follow the linter policy in [AGENTS.md](../../AGENTS.md#lean-and-api-policy).
Existing suppressions do not authorize new ones. Preserve independent
universes where composition requires them, and test compatibility before
changing binders or public interfaces to eliminate a finding.

Downstream projects need their own root inventory and checks against their
own dependency pins. Validate their configuration before adopting enforcement;
PolyFun's root list and exception file are specific to this library.

# PolyFun — AI Agent Guide

PolyFun is a Lean 4 library for polynomial interfaces, programs, machines,
interaction trees, generic open-system composition, program logic, and
realizability. It extends Mathlib and CSLib. Cryptographic security
notions belong in [VCVio](https://github.com/Verified-zkEVM/VCVio): security
experiments, distinguishing advantage, adversary classes, negligibility, hardness
assumptions, named reductions and scheme-specific proofs.

`AGENTS.md` is the canonical agent guide, and `CLAUDE.md` is its symlink.
Human readers should start with [README.md](README.md) and the
[documentation hub](docs/README.md). [CONTRIBUTING.md](CONTRIBUTING.md)
is the attribution and contribution policy.

## Start and validate

```bash
lake exe cache get
lake build
./scripts/validate.sh --lint --test --axioms
```

The wrapper builds the production and example libraries and the executable entry point. It
checks module, import, and documentation integrity. Its flags add linters, regressions, both
separate consumers, CLI and filesystem tests, and the zero-debt axiom gate. See
[validation](docs/development/validation.md).

`lake test` builds `PolyFunTest`. The environment linters cover the production and example
roots in `lintDriverArgs`, with tests excluded. Run them one root per process, because a single
`lake lint` over every root runs out of memory (see
[lint policy](docs/development/linting.md#commands-and-coverage)). Use
`lake exe runLinter --trace <root>` after a fresh build to inspect the checks.

## Source map and dependency direction

The canonical [repository map](docs/reference/repo-map.md#conceptual-layering)
records module layering. Update it when adding a module or changing an import
boundary. Imports flow downward and must remain acyclic.

| Root | Responsibility |
|---|---|
| `PolyFun/PFunctor/` | Polynomial operations, lenses/charts, free/cofree structures, handlers, resumptions and dynamical systems |
| `PolyFun/IPFunctor/` | Indexed containers, family/single-index/two-index free programs, indexed coinduction and notation |
| `PolyFun/ITree/` | Coinductive programs with silent steps, bisimulation, handlers and traces |
| `PolyFun/Interaction/Basic/` | `TypeTree`, decorations, syntax, strategies and sequential composition |
| `PolyFun/Interaction/{TwoParty,Multiparty,Concurrent}/` | Roles, local views, concurrency, fairness and refinement |
| `PolyFun/Interaction/Interface.lean` | Shared typed interfaces and directed boundaries |
| `PolyFun/Interaction/Execution/` | Reactive/request networks, routing, budgets and assemblies |
| `PolyFun/Interaction/Open/` | Open theory/syntax/processes, observations, contextual emulation and structural realizability bridge |
| `PolyFun/Control/` | Monad/comonad/coalgebra infrastructure, LTS and program-logic kernel |
| `PolyFun/Realizability/` | Represented types, admissible state machines, representation invariance and quantitative resource certificates |
| `PolyFun/Complexity/`, `PolyFun/Logic/` | Generic resource-bound syntax and small logic helpers |
| `PolyFun/Lint/` | Environment linters that enforce the library's API conventions |
| `ToCslib/` | Lowest production layer: upstream staging for free-monad, loop, order, bitvector and polynomial lemmas |
| `ComplexityBackends/` | Optional concrete complexity backends, one subdirectory per machine model (`CslibSingleTape/`), outside the generic umbrella |
| `Examples/` | Tutorials and the Parliament case study, target `PolyFunExamples` |
| `PolyFunTest/` | Regression tests, which may import tutorials. No production library imports them |
| `PolyFunFrontier/` | Nested Lake package for the parts of PolyFun that need cslib-frontier, on cslib-frontier's toolchain and pins ([README](PolyFunFrontier/README.md)). Nothing else imports it |

Start with `PFunctor/Basic.lean`, `PFunctor/Free/Basic.lean`, `ITree/Basic.lean`,
and `Interaction/Basic/{TypeTree,Decoration}.lean` under `PolyFun/`.
CSLib owns `PFunctor.FreeM` and the functor-generic `Cslib.FreeM`. Extend them.
`ToCslib` imports core, CSLib and Mathlib, never PolyFun, a backend
or cryptography. `ComplexityBackends` imports PolyFun and `ToCslib`, and PolyFun never
imports a backend. `scripts/check-modules.sh` enforces both directions.

## Semantic boundaries

- Parameterize generic effects by an abstract monad. Keep oracle
  conventions, security policy and concrete protocol runtime semantics downstream.
- PolyFun contains no cryptographic security notions: security experiments,
  distinguishing advantage, adversary classes, negligibility, hardness assumptions,
  named reductions or schemes. The emulation judgments in `Interaction/Open/`
  (`Emulates`, `UCSecure`, `SecurelyEmulates`) are structural.
  They take the observation and the allowed classes as parameters, and VCVio
  supplies the observations and classes that make them security statements.
- `TypeTree := PFunctor.FreeM TypeTree.basePFunctor PUnit`. Its `done` and
  `node` are `@[match_pattern, reducible]` wrappers. Preserve pattern matching
  and definitional equality with the substrate.
- A coarse activation observation is not a packet-aware or probabilistic
  security observation. The structural open-process bridge does not assert
  real/ideal membership, quantitative bounds, sampler realizability, or a link
  to `CorruptionModel`. Those properties need explicit instances. Follow the
  [open-system contract](docs/guides/open-systems.md).
- `StepClass` representations need not exist for every type. Fix boundary
  encodings, and distinguish admissible local steps from whole-program resource
  bounds. Named cryptographic adversary classes remain downstream. See
  [realizability](docs/guides/realizability.md).

## Lean and API policy

All sources use module mode: header, blank line, `module`, blank line, imports,
blank line, module docstring. Use `public section` for the intended API,
`public import` for signature dependencies, plain `import` for implementation
dependencies, and `import all` for proof access to opaque bodies. Expose reducer
bodies individually when definitional equality is part of the public contract.
Broad `@[expose] public section` is forbidden under `PolyFun/Interaction/`.

`import all` opens bodies only inside the library that owns them
(`scripts/check-modules.sh`):

- Tests may open `ComplexityBackends`.
- Nothing opens a backend from `PolyFun/`, and a backend never opens `PolyFun` or `ToCslib`.
- `ToCslib/`, `Examples/`, `PolyFunParliamentMain.lean`, the consumer packages, and the
  `PolyFunTest/ModuleAPI/` canaries open nothing.

Use ordinary-import canaries and the separate documentation consumer to check
public equations. See [module APIs](docs/development/module-api.md).

Follow Mathlib naming (`{head_symbol}_{operation}_{rhs_form}`). Structures use
UpperCamelCase. Keep files below 1500 lines unless explicitly opted out.
`autoImplicit = false` is global in `lakefile.toml`. Declare variables, and do
not repeat that option per file. Lean, Mathlib and CSLib versions stay in sync.

Do not add `sorry`, `admit`, or non-standard axioms to finished work. Use `stop`
only when explicitly preserving partial proof work during a refactor. The axiom
sweep has no baseline or allowlist.

Do not disable linters to suppress errors, locally or globally. The narrow
exception is declaration-scoped `set_option linter.checkUnivs false in` for
mathematically intentional independent universes, with an adjacent explanation.
Per-declaration `@[nolint ...]` needs `Batteries.Tactic.Lint` imported. The pinned
CSLib `topNamespace` checker is unregistered. Do not add a local replacement or
namespace exceptions for its module-system limitations. See
[lint policy](docs/development/linting.md).

## Core program-logic rules

The program logic builds on core's `Std.WP` and `vcgen`. Four rules keep its readings
replaceable downstream:

1. No library declares a global instance of `WP`, `WPMonad`, `MAlgOrdered` or `MAlgRelOrdered`.
   Provide an interpretation as a construction or a `scoped` instance, in a named scope where
   users select it. Global `Prop`-valued facts about a construction, such as
   `ExactWPMonad`, `WPConjunctive` and `LawfulWPMonadAttach`, are allowed.
2. Any module may import `Std.WP` and `Std.Tactic.Do`, except under `ToCslib/`, which imports no
   module of `Std.WP`, `Std.Do` or `Std.Tactic.Do` directly. It may import `Std.Do.WP`
   transitively through CSLib's `IsMonadHom`.
3. A `@[spec]` rule for one reading is registered `scoped`, in the scope of that reading. A rule is
   global only if it holds for every interpretation it mentions, or for all parameters of the
   construction it is stated against. `specAllowlist` (`PolyFunTest/Policy/WP/Check.lean`) lists
   the global rules.
4. Only tests under `PolyFunTest/` call `vcgen` or `mvcgen`, or set `experimental.vcgen`.

`scripts/check-modules.sh` checks rules 2 and 4. `PolyFunTest/Policy/WP.lean` checks rules 1 and 3
on the elaborated environment. See
[program logic](docs/guides/program-logic.md#core-program-logic-rules).

## Attribution and documentation

Copyright headers always name **PolyFun Contributors**. Preserve the human
`Authors:` line on ordinary edits. Change it only for new or materially replaced
files. Do not add separate AI attribution. Follow the exact policy and header
in [CONTRIBUTING.md](CONTRIBUTING.md).

Docstrings describe current definitions, assumptions and live sibling APIs.
Avoid removed names, change history and reactive wording. The
[docstring guide](docs/development/docstrings.md) says what module and declaration docstrings
contain and how to keep them true. Use Mathlib-style
`/-! ## Title -/` section comments, never ASCII banners. Cite public papers
through [REFERENCES.md](REFERENCES.md). Call the proof assistant Rocq, and keep
"Coq" only inside a cited title. Its library keeps the name InteractionTrees and
its `.v` file paths, such as `Core/ITreeDefinition.v`.

Update the owning tutorial/guide/reference/development page with API and
workflow changes. Source is authoritative when prose disagrees. Promote durable
learnings into the existing docs, and keep one-time reviews and migration maps
outside the tracked tree. The [maintenance contract](docs/README.md#maintenance-contract)
and [review guide](docs/development/review-hardening.md) apply to every change.

## Writing

Before you draft or revise prose, follow the
[writing workflow](docs/development/write-technical-prose.md). Apply it to documentation, docstrings, comments,
commit messages, PR and issue text, and review comments. The
[writing guide](docs/development/writing.md) gives advice. Keep claims, hypotheses, uncertainty,
and requirement strength unchanged. CONTRIBUTING owns the contribution requirements.

You can use `scripts/check-writing.py` for optional suggestions on changed prose and drafts.
Read each suggestion in context. Leave clear, correct text alone.

## Generated files and scripts

`PolyFun.lean`, `ToCslib.lean` and `ComplexityBackends.lean` are
generated. Never hand-edit them. Stage new, deleted and renamed source files before
you run `./scripts/update-lib.sh`. Pass `ToCslib` or `ComplexityBackends`
to regenerate another umbrella. See
[generated files](docs/development/generated-files.md).

Tutorial modules use a glob target and need no generated umbrella. The optional
case-study root `Examples/Parliament.lean` is generated with
`./scripts/update-lib.sh Examples.Parliament`. Stage new case-study modules first.
Core libraries may not import examples, tests, or `PolyFunParliamentMain`.

Add repository scripts only for concrete recurring workflows under
[the scripts policy](CONTRIBUTING.md#repository-scripts). Reuse existing drivers
for validation. Keep temporary probes outside the tracked repository.

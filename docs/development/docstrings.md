# Docstring Guide

This guide says what a module docstring and a declaration docstring contain, and how to keep them
true as the code changes. [CONTRIBUTING.md](../../CONTRIBUTING.md#documentation-expectations)
gives the requirements. The [writing guide](writing.md) gives advice on the prose itself.

A library that builds on PolyFun, such as VCVio or ArkLib, can follow this guide and keep a short
guide of its own for the declarations of its domain, with a link here for the rest.

## Module docstrings

Follow the Mathlib layout. Each item after the title is present only when it has content:

1. `# Title`: a noun phrase for the topic.
2. An opening of a few sentences: what the file defines, what each main object means, and what a
   user needs it for. Say what things mean before saying how they are built.
3. `## Main definitions` and `## Main statements`: one bullet per main declaration, with its full
   namespaced name in backticks and a few words on what it is or says. List the declarations that
   a user of the file looks for, not every lemma.
4. `## Implementation notes`: design choices a reader needs, such as why a definition is
   `@[reducible]`, why a lemma is not `@[simp]`, or why an instance is `scoped`.
5. `## References`: the papers the file follows, cited through
   [REFERENCES.md](../../REFERENCES.md).

Use these heading names and no others for these roles. Tactic files use `## Tactics`, with one
bullet per tactic and the goals it handles. Sections inside a file use `/-! ## Title -/` section
comments.

Choose the amount by the kind of file:

| Kind | Example | Module docstring |
|---|---|---|
| API file: defines a concept, interface, handler, interpretation or headline theorem | `PolyFun/PFunctor/Free/Cost.lean` | The full layout |
| Lemma file: lemmas about definitions made elsewhere | `PolyFun/PFunctor/Free/Cost/Support.lean` | Title, an opening that names the definitions, and a short `## Main statements` when a few results stand out |
| Umbrella file: imports only | `PolyFun.lean` | Bare, as CONTRIBUTING.md requires |

A module docstring describes its own file. To mention a definition in another file, name it and
give the file in words ("`PFunctor.FreeM.liftM`, defined in `PolyFun/PFunctor/Free/Basic.lean`").
Do not describe it as if it were here.

## Declaration docstrings

Give every main definition a docstring of one to six lines. It says:

- What the definition computes or represents.
- What state or data it carries, for a handler, a structure or a machine.
- How to run or use it.
- What it is for in a proof, when that is not clear from the above.
- Why a caller would choose it over the obvious alternative, when there is a reason. For example,
  `PFunctor.FreeM.measureFold` takes arbitrary per-operation measures, while
  `PFunctor.FreeM.denote` uses the answer measures of a `PFunctor.AnswerMeasure` instance.

For a main theorem, state in words what the statement means, with its hypotheses. Do not
restate the Lean term symbol by symbol.

Some kinds of declaration need specific content:

- **Handler.** Say what one request does, in which monad, and what state it threads. For
  example, a `PFunctor.Handler m q` answers each position `a` of `q` with a computation
  `h a : m (q.B a)`, and with `m := StateT σ n` it threads one shared state through every call.
- **Interpretation or reading.** Say which interpretation a statement uses and how a user selects
  it. A program-logic reading is a construction or a `scoped` instance, and its docstring names
  the scope, for example `open scoped PFunctor.FreeM.DemonicWP`.
- **Bound or budget.** Say what is counted: every call, the calls of one kind, or a charge
  `c : P.A → ω` per call. Say whether a call whose answer type is empty is counted. For example,
  `PFunctor.FreeM.IsChargeBound` counts such a call, because the call is made even though no run
  completes it.
- **Measure.** Say which measures give the probabilities, whether the result is a probability or
  a subprobability measure, and what happens at a continuation that is not measurable.

## Keep docstrings true

A docstring usually becomes wrong when the code changes and the text does not. These rules
prevent the common cases:

1. **Change the text with the code.** When you rename a declaration, change a statement, add a
   hypothesis or change an attribute, update the docstrings and Main lists that mention it in
   the same commit. Search the comments as well as the code for the old name.
2. **Name only declarations that exist.** Write the full namespaced name in backticks, so that a
   reader can search for it and a checker can resolve it. A Main-list entry names a declaration
   in the same file.
3. **Write only what the code shows.** State an attribute, a typeclass or an instance only if the
   code has it. If you are not sure that a sentence is true, check the code or leave the sentence
   out. When two readings of a sentence both sound plausible, write the smallest Lean example that
   separates them, and state the result in one sentence. For example, in `WriterT ω Option` a
   failing call discards the charges logged before it, while `OptionT (WriterT ω Id)` keeps them.
   A name check does not catch errors of this kind.
4. **Describe the library as it is.** Do not write history or plans in a docstring: "now",
   "new", "legacy", "previously", "currently", "replaces", "planned". Do not list the callers of
   a declaration ("used by", "downstream"): the list goes stale, and a search finds the callers.
   History belongs in commit messages and PR descriptions. The reason a caller would choose a
   definition is not history. Keep it when you remove the history around it.
5. **Define project terms.** A word that a definition in the file introduces can appear after
   that definition. Replace any other project term with the plain statement it stands for.

## Libraries that build on PolyFun

A law that holds for every monad, interface or measure belongs in PolyFun. State the law and its
hypotheses at the PolyFun declaration. A library that uses it gives the concrete use in its own
docstring, for example the oracle interface and the answer measures it instantiates.

A PolyFun docstring names no declaration, file or concept of a library that builds on PolyFun.
When a downstream docstring shows that a PolyFun docstring is unclear or wrong, fix the PolyFun
docstring in a PolyFun pull request.

## Examples

These pairs show the rules on PolyFun declarations. The "before" texts are written for this
guide.

| Before | After | Reason |
|---|---|---|
| "Computes the cost bound of the program." (`PFunctor.FreeM.IsChargeBound`) | "With `s` already spent, the amount spent along every branch of `x`, call by call, stays at most `B` under the charge `c`." | Say what is counted and that it is a property, not a computation. Declaration content, rule 3. |
| "This replaces the old budget predicate. Downstream code should use it." | "A charge bound is the additive case of `PFunctor.FreeM.IsRollBound`, whose state is the amount spent (`PFunctor.FreeM.isChargeBound_iff_isRollBound`)." | No history and no reference to callers. Rule 4. |
| "Interprets the program probabilistically." (`PFunctor.FreeM.denote`) | "The measure fold under the answer measures of `PFunctor.AnswerMeasure`. Every program denotes a subprobability measure." | Say which measures and which kind of measure. Declaration content. |

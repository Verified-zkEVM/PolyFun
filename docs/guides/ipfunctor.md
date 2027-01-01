# Indexed Polynomial Functors (`IPFunctor`)

Use indexed polynomials when the available requests or their response types
depend on a protocol state. Start with the [indexed program tutorial](../tutorials/indexed-programs.md)
for code, or the definitions below for the container interpretation.

## Why indexed polynomial functors

A **two-index polynomial functor** `IPFunctor I J` is the container form of a
functor between indexed family categories `(I → Type) → (J → Type)`,
corresponding to the polynomial diagram

```
I ←—— E ——▶ B ——▶ J
```

Equivalently, the data is

- `A : J → Type*` — the head shapes available at each output index `j : J`;
- `B : (j : J) → A j → Type*` — the child family for each shape;
- `src : (j : J) → (a : A j) → B j a → I` — the *source* index in `I` from
  which each child is drawn.

The associated object action is

```
P.Obj X j = Σ a : P.A j, (b : P.B j a) → X (P.src j a b)
```

so a child at position `(j, a, b)` lives in the fiber `X (P.src j a b)`.

The **endomorphic specialization** `IPFunctor.Endo I := IPFunctor I I` is the
case where input and output indices coincide. Free monads, indexed monads, and
`do`-notation only make sense in the endomorphic case (a free monad arises from
an endofunctor, not an arbitrary functor between family categories).

With `[Unique J]`, `IPFunctor.toPFunctor` (definitionally `fiberPFunctor`)
selects the unique output fiber and forgets its source-index map. The conversion
does not require `[Unique I]`. That assumption belongs to
`IPFunctor.toPFunctor_injective`, which proves that the conversion loses no
information when both index types are unique. Free-tree erasure still requires
`[Unique I]` to identify the source indices of continuations.

References:
[`REFERENCES.md`](../../REFERENCES.md). Hancock-Setzer 2000,
Altenkirch-Ghani-Hancock-McBride-Morris 2015 (*Indexed Containers*) — the
indexed/dependent containers literature is the natural home for the state-typed
free monads here. Atkey 2009 (*Parameterised Notions of Computation*) — the
indexed-monad shape that `IPFunctor.FreeM₂` instantiates.

## File index

| File | Purpose |
|------|---------|
| [`PolyFun/IPFunctor/Basic.lean`](../../PolyFun/IPFunctor/Basic.lean) | `IPFunctor I J` structure (fields `A`, `B`, `src`), `Endo I := IPFunctor I I` abbrev, `Obj`, fiberwise `map` and functor laws, `CoeFun`, `Zero`, `One`, `toPFunctor`, `sigmaPFunctor`, coproducts `sum` / `sumULift`, composition `Q ◃ P`, `DeterministicTransitions`. |
| [`PolyFun/IPFunctor/M.lean`](../../PolyFun/IPFunctor/M.lean) | `IPFunctor.IM P i`, the indexed final coalgebra for `P : Endo I`: audit-visible sigma-erased representation with root/all-edge coherence, constructor/destructor equivalence, corecursor equations, uniqueness, and a cast-free indexed bisimulation principle. |
| [`PolyFun/IPFunctor/Nested.lean`](../../PolyFun/IPFunctor/Nested.lean) | Nested inductive types as indexed W-types: the indexed W-type `IPFunctor.W P i`, container families `ContainerFamily J` with `Tree R α j` and its container presentation `treeEquiv` [AAG05], nested signatures `NestSig J` with the nested type `T`, `equivW : S.T ≃ S.compPFunctor.W`, the mutual translation `mutualPoly : Endo (Option J)` with `equivMutual`/`equivMutualAux`, the recursor correspondence `rec_toW`/`rec_toWAux`, good algebras (`IPFunctor.W.IsGood`, `equivOfGood`, `rec_corr`, `rec_unique`, `NestSig.equivOfGood`, `rec_fold_toW`), and iterated nesting `ContainerFamily.comp`/`compTreeEquiv`. |
| [`PolyFun/IPFunctor/Free/Family.lean`](../../PolyFun/IPFunctor/Free/Family.lean) | **Primitive `IPFunctor.IFreeM P X : I → Type`** for `P : Endo I` and `X : I → Type` (state-indexed return family). Family-polymorphic `bind` and `imap` with independent leaf universes, the bind and map laws, `inductionOn`, `construct`, `mapM`, `toSigmaFreeM`, injectivity / equation lemmas. |
| [`PolyFun/IPFunctor/Free/Basic.lean`](../../PolyFun/IPFunctor/Free/Basic.lean) | `IPFunctor.FreeM P s α := IFreeM P (fun _ => α) s` — the constant-family specialization. Constructors `pure` / `liftBind` (as `@[match_pattern]` aliases over `IFreeM`), `lift` (shape) / `liftObj` (object), `bind` (state-polymorphic), `Functor` / `LawfulFunctor`, `inductionOn`, `construct`, `mapM`, `erase` (forgetful to `PFunctor.FreeM` under `[Unique I]`), `toSigmaFreeM`. |
| [`PolyFun/IPFunctor/Free/Indexed.lean`](../../PolyFun/IPFunctor/Free/Indexed.lean) | `IPFunctor.FreeM₂ P s t α := IFreeM P (fun u => PSigma (fun _ : u = t => α)) s` — the terminal-state-marker specialization. `bind` chains indices positionally; carries `IndexedMonad` / `LawfulIndexedMonad` instances. Forgetful coercion `toFreeM`. |
| [`PolyFun/IPFunctor/Free/Bound.lean`](../../PolyFun/IPFunctor/Free/Bound.lean) | Roll bounds on `IFreeM` whose check and cost read the state (`IsRollBound`), the subtractive charge bound `IsChargeBound` and the total bound `IsTotalRollBound`; budgets add under `bind` across leaf universes; defined by `PFunctor.FreeM.IsRollBound` through `toSigmaFreeM`; `FreeM` / `FreeM₂` abbreviations for dot notation. |
| [`PolyFun/IPFunctor/Free/Bound/Traversal.lean`](../../PolyFun/IPFunctor/Free/Bound/Traversal.lean) | Roll and charge bounds under `IFreeM.traverse`: preservation along a state-dependent budget relation, reflection for surjective response maps, and the charge forms `IsChargeBound.traverse`, `IsChargeBound.of_traverse`, `isChargeBound_traverse_iff`. |
| [`PolyFun/IPFunctor/Free/Bound/Loops.lean`](../../PolyFun/IPFunctor/Free/Bound/Loops.lean) | Bounds for `List.foldlM` and Batteries' dependent `Fin.dfoldlM` over `FreeM₂ P s s`, through any monad structure whose `pure` and `bind` are those of `FreeM₂` (`FreeM₂.IsDiagonalMonad`): combined roll bounds, summed and uniform charge bounds, and preservation of a predicate on every shape; the same bounds for the tuple sequencer `FreeM₂.seqPi`. |
| [`PolyFun/IPFunctor/Free/Tuple.lean`](../../PolyFun/IPFunctor/Free/Tuple.lean) | `FreeM₂.seqPi`, sequencing a dependent tuple of programs `(i : Fin k) → FreeM₂ P s s (β i)` into one returning `(i : Fin k) → β i`, with the definitional equations `seqPi_zero` / `seqPi_succ` and `seqPi_unique`. |
| [`PolyFun/IPFunctor/Free/Lens.lean`](../../PolyFun/IPFunctor/Free/Lens.lean) | `IFreeM.mapLens`: transport of a tree along a lens, cast-free along the coproduct injections, injective along them, and its action on roll bounds. |
| [`PolyFun/IPFunctor/Free/Fold.lean`](../../PolyFun/IPFunctor/Free/Fold.lean) | `IPFunctor.FoldAlgebra P D` and the whole-tree fold `IFreeM.fold`, with `fold_rel`, `fold_fusion`, `fold_unique`, and `fold_bind`. |
| [`PolyFun/IPFunctor/Free/Reindex.lean`](../../PolyFun/IPFunctor/Free/Reindex.lean) | `IPFunctor.Reindexing P Q f` across index types and `IFreeM.reindex`, with identity, composition, transport, and interpretation laws. `Lens.toReindexing` views an indexed lens as a reindexing along `id`. |
| [`PolyFun/IPFunctor/Free/Traversal.lean`](../../PolyFun/IPFunctor/Free/Traversal.lean) | `IPFunctor.Traversal P Q State` and `IFreeM.traverse`, carrying a state into each child and replacing leaves by trees; composition, identity, and interpretation laws. `Reindexing.toTraversal` relates traversals to reindexing. |
| [`PolyFun/IPFunctor/Lens/Basic.lean`](../../PolyFun/IPFunctor/Lens/Basic.lean) | `IPFunctor.Lens P Q` — Cartesian lens between indexed polynomials with the source-index preservation law `src_eq`. Identity, composition, coproduct injections `inl` / `inr` / `inlULift` / `inrULift` and copairing `sumPair`, `Lens.Equiv`. |
| [`PolyFun/IPFunctor/Chart/Basic.lean`](../../PolyFun/IPFunctor/Chart/Basic.lean) | `IPFunctor.Chart P Q` — covariant chart (dual to lens) with `src_eq` in the chart direction. Identity, composition, `Chart.Equiv`. |
| [`PolyFun/IPFunctor/Equiv/Basic.lean`](../../PolyFun/IPFunctor/Equiv/Basic.lean) | `IPFunctor.Equiv P Q` (`≃ₚ`) — structural equivalence with fiberwise `A` / `B` equivalences plus `src_eq`. |
| [`PolyFun/IPFunctor/Notation.lean`](../../PolyFun/IPFunctor/Notation.lean) | `@[doElem_elab]` overrides for the pinned Lean toolchain, making ordinary `do { let x ← e; … }` elaborate to `IPFunctor.FreeM.bind`-trees. Custom diagnostics for state mismatches and non-polymorphic remainders. |
| [`PolyFun/IPFunctor/Notation/Indexed.lean`](../../PolyFun/IPFunctor/Notation/Indexed.lean) | `do`-notation for `IPFunctor.FreeM₂`. Statically-tracked intermediate states; chains of any length compose. Adds the `Pure (IPFunctor.FreeM₂ P s s)` instance. |
| [`PolyFun/IPFunctor/Notation/Deterministic.lean`](../../PolyFun/IPFunctor/Notation/Deterministic.lean) | `do`-notation for `IPFunctor.FreeM` with a `DeterministicTransitions P` class. Specializes `IPFunctor.FreeM.lift`-style steps to a concrete source index. |
| [Indexed tutorial](../../Examples/Tutorials/IndexedPrograms.lean) | A two-phase protocol using `FreeM₂`, deterministic `FreeM`, and sigma erasure. [Regression tests](../../PolyFunTest/IPFunctor/Examples.lean) check information loss and the empty-result round-trip. |
| [`PolyFun/Control/Monad/Indexed.lean`](../../PolyFun/Control/Monad/Indexed.lean) | Atkey indexed-monad class (`IndexedMonad`, `LawfulIndexedMonad`) and the trivial-`Unit` instance. |
| [`PolyFun/Control/Monad/Graded.lean`](../../PolyFun/Control/Monad/Graded.lean) | Graded monads over a monoid (`GradedMonad`, `LawfulGradedMonad`), the trivial `Unit` grading, and the indexed monad of a grading over a group (`GradedMonad.toIndexedMonad`). Free programs within a charge budget are an instance (`FreeM.Budgeted`, [interaction cost](cost.md#measured-and-budgeted-programs)). |

## Mental model

### `IPFunctor I J` (general, two-index)

Read the three fields as: "at output index `j`, the agent may select a shape
`A j`; each shape carries a response set `B j a`; once response `b` is fixed,
the child sits in the fiber `X (src j a b)` over its source index in `I`."
The general two-index version captures functors between family categories;
composition `Q ◃ P : IPFunctor I K` of `P : IPFunctor I J` and
`Q : IPFunctor J K` realises functor composition. Free constructions are
*not* defined on the general object — they require an endofunctor.

### `IPFunctor.Endo I` (endomorphic, where free monads live)

`Endo I = IPFunctor I I` is the case where input and output indices coincide.
Conceptually, "from state `s`, the agent may select shape `A s`; each shape
carries response set `B s a`; once response `b` is fixed, the state advances
to `src s a b`." This is the only case where `IFreeM` / `FreeM` / `FreeM₂`,
`IndexedMonad`, and `do`-notation make sense.

### `IPFunctor.IM P i` (indexed final coalgebra)

`IM P i` is the coinductive counterpart of `IFreeM`: a potentially infinite
`P`-tree rooted at index `i`, where every child is forced into the fiber named
by `P.src`. Its implementation is an ordinary M-tree over `P.sigmaPFunctor`
plus a proposition-valued coherence invariant at every finite vertex. The
client-facing final-coalgebra API is `dest` / `mk` / `corec`, with defining
equation, uniqueness, and `corec dest = id`.

### `IPFunctor.IFreeM P X s` (primitive: state-indexed return family)

A well-founded tree starting at state `s` with `X s`-leaves (the leaf type
depends on the leaf state). Different branches can end at *different* leaf
states because `liftBind`'s source map `src` may produce different results for
different responses, and a leaf's payload type may depend on the state it
sits in.

This is the **primitive** indexed free construction. The bind shape

```lean
protected def bind {Y : I → Type w} :
    {s : I} → IFreeM P X s → (∀ s', X s' → IFreeM P Y s') → IFreeM P Y s
```

takes a family-polymorphic continuation: a function from each leaf state `s'`
and the leaf payload `X s'` to a continuation tree returning `Y`-leaves.
The leaf family `X : I → Type v` and the continuation's family `Y` live in
independent universes, so a bind can, for example, turn Boolean leaves into
type-valued leaves. `bind_pure_right` and `bind_assoc` hold across independent
leaf universes, and `imap` is the bind whose continuation returns a leaf
(`imap_eq_bind`). `FreeM.bind` keeps one value universe. `FreeM₂.bind` and
`FreeM₂.map` allow independent input and output value universes, but `FreeM₂`
`do`-notation still elaborates every step at the block's value universe.

Specializing the return family `X` recovers the two distinguished cases:

- Constant family `X = fun _ => α` → `IPFunctor.FreeM P s α`
- Terminal-state marker `X = fun u => PSigma (fun _ : u = t => α)` →
  `IPFunctor.FreeM₂ P s t α`

### `IPFunctor.FreeM P s α` (constant family)

A tree where all leaves carry values of the same type `α`, but the *leaf
state* can vary across branches. **Not** a `Monad` — its bind takes a
state-polymorphic continuation `(s' : I) → α → IPFunctor.FreeM P s' β`,
which corresponds exactly to `IFreeM.bind` at the constant family.

The induction principle (`IPFunctor.FreeM.inductionOn`) takes a state-indexed
motive `C : ∀ s, IPFunctor.FreeM P s α → Prop` — necessary because `liftBind`'s
continuation lands at a different state from its parent.

On an interface with a unique index, `IPFunctor.FreeM.eraseEquiv` identifies
indexed programs with ordinary trees. The equation `IPFunctor.FreeM.erase_bind`
transports sequencing. It uses uniqueness at each leaf to choose the continuation.

### `IPFunctor.FreeM₂ P s t α` (terminal-state marker)

A tree where *all* leaves are at the same post-state `t`. The leaf payload
type encodes this as `PSigma (fun _ : u = t => α)` — a leaf at state `u`
carries both a proof that `u = t` and a value of type `α`. The type forces
every leaf to sit at `t`.

Strictly more restrictive than `FreeM`, but in return:

- `IPFunctor.FreeM₂.bind` is a genuine indexed bind:
  `FreeM₂ P s t α → (α → FreeM₂ P t u β) → FreeM₂ P s u β`. Implemented
  by `IFreeM.bind` with an `h ▸ g a` transport across the equality witness.
  The input value type `α` and the output value type `β` may live in different
  universes, and so do the laws `bind_pure_right`, `bind_assoc` and
  `map_eq_bind_pure` (`x.map f = x.bind fun a => pure (f a)`).
- `IPFunctor.FreeM₂` carries a `LawfulIndexedMonad I (IPFunctor.FreeM₂ P)`
  instance, so it can be used via the Atkey `ipure` / `ibind` interface.

Use `FreeM₂` when you want static guarantees about the post-state of a
computation (session-typed protocols are the canonical example).

### Comparison

| | `IFreeM P X s` | `FreeM P s α` | `FreeM₂ P s t α` | `PFunctor.FreeM Q α` |
|---|---|---|---|---|
| Primitive vs derived | primitive | constant-family specialization | equality-tagged specialization | non-indexed analogue |
| Leaf type | `X s` (varies per leaf state) | `α` (constant) | `α` (gated by `u = t`) | `α` (constant, no index) |
| Tracks pre-state | yes | yes | yes | no |
| Tracks post-state | per leaf (data-dependent) | per leaf (data-dependent) | uniformly (static) | n/a |
| Is a `Monad` | no | no | no (but is `IndexedMonad`) | yes |
| Suitable for `do`-notation | no | via custom elaborator | via `ipure` / `ibind` | yes |
| `bind` continuation shape | `∀ s', X s' → IFreeM P Y s'` | `(s' : I) → α → FreeM P s' β` | `α → FreeM₂ P t u β` | `α → PFunctor.FreeM Q β` |

### Roll bounds

`IPFunctor.IFreeM.IsRollBound x budget canRoll cost` is the indexed analogue of
[`PFunctor.FreeM.IsRollBound`](../../PolyFun/PFunctor/Bound.lean): along every
branch, a `liftBind` at shape `a : P.A s` must pass `canRoll s a b` and moves the
budget to `cost s a b`. The check and the cost see the state, so a budget can
charge a request differently in different protocol phases. The bound is the
plain bound of the Σ-bundled erasure, whose positions carry the state
(`isRollBound_toSigmaFreeM_iff`).

- `IsChargeBound x c n` — the charges `c s a` along every branch add up to at
  most `n`. This is the subtractive budget that
  `PFunctor.FreeM.isRollBound_iff_wpFold_charge` reads as a worst-case charge.
- `IsTotalRollBound x n` — at most `n` rolls along every branch; the unit
  charge bound by `Iff.rfl`.

Both budgets add under `IFreeM.bind` (`isChargeBound_bind`,
`isTotalRollBound_bind`), also when the continuation changes the universe of the
leaf family. A per-port query budget is a charge that is one at calls of that
port and zero elsewhere. `FreeM.IsRollBound` and `FreeM₂.IsRollBound`, with
their charge and total specializations, are abbreviations that give dot notation
on those types.

The bounds unfold one constructor at a time by `Iff.rfl`, so the constructor
form `⟨hcan, fun y => …⟩` proves them directly. Over a concrete polynomial
declared by a plain `def`, a `liftBind` tree is well typed only after the
polynomial unfolds, so `rw` and `simp` with the `liftBind` lemmas fail at their
implicit transparency. Declare such a polynomial with `abbrev`, or use the
constructor form; [`BoundTests.lean`](../../PolyFunTest/IPFunctor/BoundTests.lean)
does the latter for a register-machine signature with oracle ports.

### Command substitution and combined budgets

[`Free/Substitution.lean`](../../PolyFun/IPFunctor/Free/Substitution.lean)
defines `CommandSubstitution P Q`: at each state `s` and shape `a : P.A s`,
provide a `Q`-tree whose leaf at `t` carries
`{b : P.B s a // P.src s a b = t}`. The equality ensures that the continuation
for response `b` starts at the replacement tree's terminal state.
`x.substitute h` extends this assignment through the existing `fold` and `bind`.
It keeps pure leaves, including their state-dependent types, and binds each
replacement to the recursively translated continuations.

`substitute_pure` and `substitute_liftBind` are simp equations;
`substitute_bind` preserves sequencing across independent leaf universes.
For a lens `l`, `Lens.toSubstitution` supplies its single-node trees, and
`substitute_toSubstitution` identifies their extension with `mapLens l`.

[`Bound/Substitution.lean`](../../PolyFun/IPFunctor/Free/Bound/Substitution.lean)
provides `IsChargeBound.substitute`: if `x.IsChargeBound c n` and every
`h s a` has target charge bound `c s a`, then `x.substitute h` has target
charge bound `n`. `IsChargeBound.substitute_mul` allows each replacement to
cost at most `k * c s a` and concludes a bound of `k * n`, including `k = 0`.

In `Free/Bound.lean`, `IsChargeBound.mul` scales a charge and its budget
together. In `Bound/Substitution.lean`, `isChargeBound_sum` combines bounds for
every member of a finite family: charges `c i` bounded by budgets `b i` give the summed charge
`fun s a => ∑ i, c i s a` bounded by `∑ i, b i`. These are simultaneous
bounds on every path, so the sum is valid even when different paths attain
different component maxima. An empty family gives the zero charge bound.

The [substitution regressions](../../PolyFunTest/IPFunctor/Substitution.lean)
exercise changing states, dependent leaves, multi-node replacements, label
budgets, and rejection of an insufficient target budget.

### Forgetful maps

- `IPFunctor.FreeM₂.toFreeM : FreeM₂ P s t α → FreeM P s α` — always available;
  drops the equality witness from each leaf payload.
- `IPFunctor.FreeM.erase : FreeM P s α → P.toPFunctor.FreeM α` — available only
  when `[Unique I]`; drops the entire indexing.
- `IPFunctor.FreeM.toSigmaFreeM : FreeM P s α → P.sigmaPFunctor.FreeM α` —
  available for *any* index type; Σ-bundles the originating state into each
  position, so the result sits over `P.sigmaPFunctor` (positions of type
  `Σ s : I, P.A s`) rather than the flat `P.toPFunctor`. Use this when the
  index type is not a `Unique` but you still want to hand the tree to
  `PFunctor`-shaped APIs. Worked example in
  [`Examples.lean`](../../PolyFunTest/IPFunctor/Examples.lean).

The reverse directions do not in general exist: `FreeM P s α` may have
non-uniform leaf states (so no single `t` for `FreeM₂`), and re-attaching
non-trivial state information to a `PFunctor.FreeM` requires choosing a
fixed `s`.

## Morphisms: lenses, charts, structural equivalences

Lenses, charts, and structural equivalences live in the parallel files
`Lens/Basic.lean`, `Chart/Basic.lean`, and `Equiv/Basic.lean`. All three are
defined on the *general* two-index `IPFunctor I J` — they do not require
endomorphism.

The key addition over the non-indexed
[`PFunctor.Lens`](../../PolyFun/PFunctor/Lens/Basic.lean) is the **source-index
preservation law** `src_eq`, which says the source index in `I` of a pulled-
back (or pushed-forward) response agrees with that of its image. The law is
equality of *index values*, not of types — so most concrete morphisms discharge
it by `rfl`. Object maps along a lens / chart, however, may need to transport
children through `src_eq` because they live in fibers over `src ...`.

Structural equivalences convert canonically to both `Lens.Equiv` and
`Chart.Equiv`, including identity, composition, inverse, and round-trip laws.
Of the monoidal / distributive layer of `PFunctor.Lens`, only the coproduct
injections and copairing are mirrored (see *Coproducts* below).

## Composition

For `P : IPFunctor I J` and `Q : IPFunctor J K`, the composition `Q ◃ P` is
an `IPFunctor I K` realising the functor composition `Q ∘ P`. Positions at
output index `k` are `Q`-shapes paired with, for each `Q`-response, a
`P`-shape at the source index; responses are pairs `(b_Q, b_P)`; sources
chase through the inner `P.src`. See `IPFunctor.comp` in
[`Basic.lean`](../../PolyFun/IPFunctor/Basic.lean).

Composition is *not* defined on the endomorphic `Endo I` alone — it crucially
needs distinct input and output indices to type-check in general.

## Coproducts

`IPFunctor.sum P Q` offers at each output index `j` the shapes of both
summands, `P.A j ⊕ Q.A j`, and a shape keeps the responses and source indices
of its summand. As with the sum `P + Q` (`PFunctor.add`), the response and
source maps are `Sum` recursors, so on `Sum.inl a` they reduce to those of `a` by `rfl`; the summands
share one response universe. `IPFunctor.sumULift P Q` allows independent
response universes by lifting each summand's responses to their maximum, so a
command signature whose kinds have responses in different universes is the
lifted coproduct of one polynomial per kind.

`Lens.inl` / `Lens.inr` and `Lens.inlULift` / `Lens.inrULift` are the
injections, and `Lens.sumPair` is the copairing (`sumPair_comp_inl`,
`sumPair_comp_inr`). `IFreeM.mapLens l` (in
[`Free/Lens.lean`](../../PolyFun/IPFunctor/Free/Lens.lean)) relabels the
shapes of a tree along `l`, reads its responses back, and transports each
continuation along `src_eq`. Along an injection that law is `rfl`, so
`mapLens Lens.inl` commutes with `liftBind` without a cast
(`mapLens_inl_liftBind`) and is injective (`mapLens_inl_injective`). Roll
bounds whose check and cost are read through `l.toFunA` transport along any
lens (`IsRollBound.mapLens`), and along `Lens.inl` the bound of the embedded
tree is the bound of the original with the left-summand checks
(`isRollBound_mapLens_inl_iff`).

## Folds, reindexing, and traversals

`IPFunctor.FoldAlgebra P D` interprets one constructor from the meanings of its
children, each at the child's own index; `IFreeM.fold` interprets a whole finite
tree with a leaf map and such an algebra. Unlike an effect handler, an algebra
need not choose a single response, and function-valued carriers can delay the
evaluation of children, including children under a language's binders.
`fold_rel`, `fold_fusion`, and `fold_unique` separate constructor reasoning from
whole-tree induction. `fold_bind` folds a bind by folding each continuation at its
leaf, with the two leaf families and the carrier in independent universes. The algebra is
named `FoldAlgebra` so that `open IPFunctor` leaves Mathlib's `Algebra` unshadowed.

`IPFunctor.Reindexing P Q f` translates the constructors of `P : Endo I` into
those of `Q : Endo J` along a change of index `f : I → J`, together with argument
positions; its `source` equation says that translated children sit at translated
indices. `IFreeM.reindex` applies it with an explicit leaf map. `reindex_id`,
`reindex_comp`, and `reindex_cast` give its identity, composition, and transport
laws, and `fold_reindex` relates interpretation before and after a reindexing.
An indexed [lens](#morphisms-lenses-charts-structural-equivalences) between
endomorphic polynomials is a reindexing along `id` (`Lens.toReindexing`, with
`src_eq` as its source equation); `reindex_toReindexing_comp` fuses reindexing
along successive lenses into reindexing along their composite.

`IPFunctor.Traversal P Q State` carries a state `State i j` into each child and
may change it under each constructor, as a renaming, type instantiation, or
substitution does when it enters a binder. `IFreeM.traverse` replaces leaves by
whole trees. `traverse_comp` fuses traversals through `Traversal.comp`;
`traverse_identity` accepts any equality witness between its source and target
judgments and returns the transported tree. `fold_traverse` and
`fold_traverse_rel` reduce interpretation after a traversal to a fold carrying the
state, and constructor-local compatibility to all trees. `Reindexing.toTraversal`
is the traversal whose state `PLift (f i = j)` records the translated judgment;
with pure leaves, `traverse_toTraversal` identifies traversal along it with
`reindex` followed by transport to the recorded target, and the identity
reindexing gives `Traversal.identity` (`Reindexing.toTraversal_id`).
[Ordinary-import checks](../../PolyFunTest/ModuleAPI/IndexedFold.lean) exercise
these operations on a two-sorted expression signature.

Resource bounds follow `IFreeM.IsRollBound.reindex`: checks and costs are
read through the translated operation. `isRollBound_reindex_iff` additionally
requires every source answer to be represented by a target answer. Without
that surjectivity condition, reindexing can discard an expensive branch.
The coproduct injection equivalences specialize this shared theorem.

A traversal chooses each target constructor from the traversal state, which changes
along every branch, so its target checks cannot be read through a fixed index map.
[`Bound/Traversal.lean`](../../PolyFun/IPFunctor/Free/Bound/Traversal.lean) relates
source and target budgets by a relation that may read the state.
`IsRollBound.traverse` needs related budgets to stay related through every translated
constructor and every translated leaf to be bounded at the related target budget;
`IsRollBound.of_traverse` reflects bounds when every response map is surjective, with
no condition on leaves. The weaker `IsRollBound.of_traverse_of_exists` only requires
one compatible preimage per source response at related budgets where the translated
roll is allowed. Use it when the budget relation excludes some traversal states or
only selected preimages preserve the relation.
For charges, `IsChargeBound.traverse` adds the common leaf
budget `m` (zero for pure leaves) when each translated constructor costs at most its
source, `IsChargeBound.of_traverse` needs the reverse inequality and surjectivity, and
`isChargeBound_traverse_iff` combines them for equal charges.

### Loops

`FreeM₂ P s s` has no fixed `Monad` instance, and developments may wrap it with their
own. [`Bound/Loops.lean`](../../PolyFun/IPFunctor/Free/Bound/Loops.lean) takes any monad
structure whose `pure` and `bind` are those of `FreeM₂` (`FreeM₂.IsDiagonalMonad`,
proved by `⟨fun _ => rfl, fun _ _ => rfl⟩` for the evident instance). Along
`List.foldlM` and Batteries' dependent `Fin.dfoldlM`, `isRollBound_foldlM` and
`isRollBound_dfoldlM` combine step budgets with the side conditions of
`FreeM₂.isRollBound_bind`. Charge bounds add (`isChargeBound_foldlM`,
`isChargeBound_dfoldlM`) or multiply a uniform step budget by the number of steps
(`…_of_forall`), and the `…_unit` forms preserve a predicate on every rolled shape.
The [regressions](../../PolyFunTest/IPFunctor/TraversalLoopBounds.lean) apply these
laws through a definitional wrapper with its own `Monad` instance.

The dependent-fold laws apply to `Fin.dfoldlM` itself. A dependent tuple is sequenced
by [`FreeM₂.seqPi`](../../PolyFun/IPFunctor/Free/Tuple.lean), which returns at once on
the empty tuple (`seqPi_zero`) and otherwise binds the head, then the sequenced tail,
and returns their `Fin.cons` (`seqPi_succ`); both equations hold by `rfl`. A tuple-prefix
implementation using `Fin.dfoldlM` assembles the tuple inside each step; relating it
to these equations requires bind laws and tuple identities. Direct recursion keeps
the equations definitional without choosing a diagonal monad instance. `seqPi_unique`
identifies any operation with these two equations with `seqPi`, so a sequencer defined
elsewhere through such a monad structure inherits `isRollBound_seqPi`,
`isChargeBound_seqPi` (a sum of position budgets), `isChargeBound_seqPi_of_forall`, and
`isRollBound_seqPi_unit`.
The family `β : Fin k → Type v` has one result universe, independent of the state,
shape and response universes. Universe levels cannot vary with a value-level index;
lift entries to a common universe when their original types lie in different ones.

## `mapM` and the universe constraint

For both `IPFunctor.FreeM` and `IPFunctor.FreeM₂`, `mapM` interprets into an
ordinary `Monad m`. Because the responses `P.B s a` live in `Type uB`, the
target monad must operate at that same universe: `m : Type uB → Type w`, and
the value type `α : Type uB`. This mirrors `PFunctor.FreeM.liftM` and is
enforced by the `variable` block at the top of each `mapM` section.

`IPFunctor.IFreeM.mapM` additionally takes an explicit leaf interpretation
`k : (s : I) → X s → m α` because the family `X` is state-indexed: the caller
specifies what to do with each leaf payload. `FreeM.mapM` and `FreeM₂.mapM`
specialize `k` (to `Pure.pure` and to discarding the equality witness,
respectively).

`IPFunctor.FreeM₂.mapM` deliberately targets a plain `Monad`, not an
`IndexedMonad`, because `P.src s a b` is data-dependent on `b` and so cannot
be threaded through `ibind`'s static-index signature. If you need
state-tracking on the target side, lift the responses into a state-monad and
read the state back.

## Limitations

- `IPFunctor.FreeM₂` does not support a general
  `liftObj : P.Obj (fun _ => α) s → FreeM₂ P s t α`, because `liftObj`'s post-state
  varies with the response (`P.src s a b`) while `FreeM₂` requires a
  statically chosen `t`. Where this matters, work in `FreeM` and convert when
  post-state becomes known.
- `IPFunctor.FreeM.erase` is gated on `[Unique I]` because the equivalence
  between `Endo I` and `PFunctor` only collapses at that point. An
  `[Inhabited I]` variant is conceivable (picking a designated state) but is
  not provided. For arbitrary index types, the Σ-bundled
  `IPFunctor.FreeM.toSigmaFreeM` lifts that restriction at the cost of a
  richer position type — see the *Forgetful maps* list above.
- `IPFunctor.Chart` and `Equiv` only carry the core structure today, and
  `IPFunctor.Lens` adds only the coproduct injections and copairing. The
  monoidal-product, distributive, parallel-sum, and Σ / Π combinators present in
  `PFunctor.Lens`, and the lens functoriality of `IFreeM.mapLens`, are not yet
  mirrored; add on demand.
- Several `PFunctor`-layer files have no indexed analogue yet —
  `PFunctor/{Category, Cofree, Trace}.lean`,
  `PFunctor/Lens/{Cartesian, State}.lean`, and the displayed-free family
  `PFunctor/Free/{Displayed, Displayed/*, Path, Replicate}.lean`. The
  indexed side currently has `Basic.lean`, `M.lean`,
  `Free/{Family, Basic, Indexed, Bound, Fold, Reindex, Traversal, Lens}.lean`, and the core
  `Lens`, `Chart`, and `Equiv` modules. Mirror on demand as downstream consumers require.
- The indexed roll bounds have no counterpart of `PFunctor.FreeM.ProgramProgress`
  or of the charge fold in `PFunctor/Free/WP/Charge.lean`. Reach the latter
  through `isRollBound_toSigmaFreeM_iff`.

## `do`-notation flavors

Three parallel `do`-notation files plug into Lean's extensible
do-elaborator. See the
[indexed-programs tutorial](../tutorials/indexed-programs.md) for a worked
walkthrough with a small two-phase-protocol example.

The extensible elaborator is the pinned toolchain's default, so no option is
required. All three check the expected monad type before activating, leaving
other monads in the same file unaffected. Setting `backward.do.legacy true`
selects core's non-extensible `do` elaborator, which disables these extensions.

The elaborator detectors use `Meta.withTransparency .reducible <| whnf m`
so the `IPFunctor.FreeM` / `IPFunctor.FreeM₂` head — defined as a plain
(non-`@[reducible]`) `def` aliasing the primitive `IPFunctor.IFreeM` — survives
without being unfolded. The aliased constructors `FreeM.pure` / `FreeM.liftBind`
and `FreeM₂.pure` / `FreeM₂.liftBind` are `@[match_pattern]` but also plain `def`,
so the deterministic elaborator's head check on `FreeM.liftBind` continues to fire.

| File | Monad | Continuation type | When to use |
|---|---|---|---|
| [`Notation.lean`](../../PolyFun/IPFunctor/Notation.lean) | `IPFunctor.FreeM P s α` | `(s' : I) → α → IPFunctor.FreeM P s' β` (universal) | Tail of the block is state-polymorphic (`pure`/`return`, polymorphic helpers). Custom diagnostics call out state mismatches and non-polymorphic remainders. |
| [`Notation/Indexed.lean`](../../PolyFun/IPFunctor/Notation/Indexed.lean) | `IPFunctor.FreeM₂ P s t α` | `α → IPFunctor.FreeM₂ P t u β` (statically tracked) | Chains of any length where every step's tree converges to a single post-state. Also adds the `Pure (IPFunctor.FreeM₂ P s s)` instance. |
| [`Notation/Deterministic.lean`](../../PolyFun/IPFunctor/Notation/Deterministic.lean) | `IPFunctor.FreeM P s α` with `[DeterministicTransitions P]` | `P.B s a → IPFunctor.FreeM P (next s a) β` (specialized) | Stay on single-index `IPFunctor.FreeM` for downstream compatibility; specialize `IPFunctor.FreeM.lift`-style steps via the determinism class. |

## What lives where downstream

`IPFunctor` is generic substrate, like `PFunctor`. Downstream usage that
benefits from state-gated interaction (multi-phase oracle protocols, session
types) should sit on top, not inline these constructors. Cryptographic
content remains in [`Verified-zkEVM/VCVio`](https://github.com/Verified-zkEVM/VCVio)
per the project policy in [`CLAUDE.md`](../../AGENTS.md).

## Object action

`IPFunctor.Obj` exposes `mk`, `fst`, `snd`, `rec`, `eta`, and `ext`, following
Mathlib's polynomial-object interface. Its child projection has the dependent
type `(b : P.B j x.fst) → X (P.src j x.fst b)`. Consumers should use these
operations and `map_fst` / `map_snd` rather than unfolding the Sigma encoding.

## Binding signatures and native IR

`IPFunctor.ScopedSignature` describes operations by their result sort, argument
positions, and the sorts bound in each argument. Its `Term` is an `IFreeM`:
variables are typed leaves, and constructor nodes contain their children.
This makes the polynomial structure the syntax representation itself.

An environment `Env V Γ := ∀ a, ScopedVar Γ a → V a` gives a value for each
binding position, and its sort argument is explicit. A `Renaming Γ Δ` is an
environment of variables, and a `Substitution Γ Δ` is an environment of terms.
Therefore `Env.cons`, `Env.append` and `Env.rename` act on all three, and
`Env.rename ρ τ` composes renamings. `Term.rename` and `Term.subst` lift their
environments through each argument's binder list. The identity, composition, and
single-variable substitution laws live in `Scoped.Renaming` and
`Scoped.Substitution`. `Scoped.Interpretation` folds into functions of environments
and proves `denote_rename`, `denote_subst`, and `denote_substOne` once for every
constructor algebra. Algebras receive argument meanings as functions of new bound
values, so entering a binder does not execute its body. A context has finitely many
variables, so a decidable property of every variable is decidable
(`ScopedVar.decidableForall`), and `decide` checks a property of every entry of a concrete
environment.

[`Scoped.Relative`](../../PolyFun/IPFunctor/Scoped/Relative.lean) states terms as a relative
monad in the sense of `CategoryTheory.RelativeMonad`. Contexts with renamings form the category
`ScopedContext S`, and the functor `ScopedContext.vars` sends a context to its family of
variables. The unit is `Term.var`, and the extension of a substitution, a morphism from the
variables of `Γ` to the terms over `Δ` (`substEquiv`), is `Term.subst`. The relative monad laws
are `subst_id`, `subst_var` and `subst_subst`. The functor that the relative monad induces on
contexts is renaming, by `Term.rename_eq_subst`.

A context `Ξ ++ Γ` has two blocks of positions. `x.weakenMany Ξ` moves a variable of `Γ` past
the block `Ξ`, and `x.appendLeft Γ` keeps a variable of `Ξ` at its position in front of `Γ`.
Reading `Env.append ξ η` through them gives `η` and `ξ` (`Env.rename_weakenMany_append`,
`Env.rename_appendLeft_append`). Reading through an appended pair of renamings reads each block
through its own (`Env.rename_append_renaming`), so a permutation of blocks is a renaming
assembled from these. `Renaming.swapBlocks Ξ Δ₁ Δ₂` exchanges the blocks `Δ₁` and `Δ₂` behind
`Ξ`. Reading through it exchanges their values (`Env.rename_swapBlocks`), and a term renamed by
it means in the exchanged environment what it meant before (`Term.denote_rename_swapBlocks`).

[`Scoped.Uses`](../../PolyFun/IPFunctor/Scoped/Uses.lean) records the constructors a term uses.
A `Head` is an operation together with its result sort, and `Term.heads t` is the set of heads
that occur in `t`, below any number of binders. It is a fold. Renaming keeps the heads of a term
(`heads_rename`). Substitution keeps them and adds at most the heads of the substituted terms
(`heads_subset_heads_subst`, `heads_subst_subset`). `Term.denote_congr_of_agreeOn_heads` states
that two interpretations that agree on the heads of `t` give `t` the same meaning. A side
condition `h ∉ t.heads` therefore gives each consequence of not using `h` without an induction
over terms. At a constructor, `heads_node_subset_iff` splits `t.heads ⊆ H` into the condition
on its own head and the conditions on its arguments' heads. When every constructor has finitely
many arguments, `h ∈ t.heads` and `t.heads ⊆ H` for a decidable set `H` are decidable, and
`decide` checks them on concrete terms. Both decision procedures are Boolean folds, related to
`heads` by `fold_rel`. Such a term uses finitely many heads (`Term.heads_finite`,
`Scoped/UsesFinite.lean`). `Head` is a structure rather than
the sigma type `(a : S) × σ.Op a`: through the sigma type, instance search would not find these
instances for a concrete signature.

[`Scoped.Sum`](../../PolyFun/IPFunctor/Scoped/Sum.lean) combines two signatures over the same
sorts. `σ.sum τ` has the constructors of both, and `Interpretation.sum` and
`CBVInterpretation.sum` interpret each constructor with the algebra of its summand. Both are
reducible, so `simp` with the summands' equations normalizes the reading of a concrete term.
Equations stated for arbitrary summands would not fire on a concrete term: `simp` indexes the
type arguments of `Sum.inl`, which reduce to concrete operation types there. `Term.inl` and
`Term.inr` embed the terms of a summand by `IFreeM.mapLens` along the injections
`ScopedSignature.inl` and `ScopedSignature.inr` of the syntax polynomials. An embedded term keeps
its meaning (`denote_inl`, `denoteCBV_inl`), by `fold_reindex`. It uses the images of its heads
(`heads_inl`), so the heads of one summand, such as `Set.range Head.inl`, name the fragment of the
sum's terms that use no constructor of the other. The sum's argument types are `Sum` recursors,
as in `IPFunctor.sum`; `Sum.instFintypeRec` in `ToCslib` makes them finite when both summands'
are, so `decide` checks the heads of concrete terms of a sum.

A step class can specify which local computations are admissible. Fix a
representation for every semantic sort. If each constructor preserves admissibility
for arguments evaluated at fresh bindings computed admissibly from the input, and each
variable of the context is an admissible function of the input, then so is the denotation
of the whole fixed term. For binary operations on a represented pair, `Binary.fst` and `Binary.snd`
read its two fields, and `Binary.app` combines subterms. If the class has products and every
operation is admissible on the represented pair, `Binary.denote_admissible` applies to every
fixed term in the two variables, including nested operations and repeated uses of either variable.
See [scoped-term admissibility](../../PolyFun/Realizability/Scoped.lean).

[`Scoped.DomainInterpretation`](../../PolyFun/IPFunctor/Scoped/DomainInterpretation.lean)
interprets a binding signature continuously. A `DomainInterpretation σ V` receives each
argument as a continuous function of only the variables that argument binds, over an
unbundled family of omega-complete partial orders `V`. `Term.denoteDomain` folds it into
continuous functions of the environment. It satisfies `denoteDomain_rename`,
`denoteDomain_subst` and `denoteDomain_substOne` for every such algebra. Because arguments
arrive as continuous functions, a constructor can also take a least fixed point of one.
`Term.denoteDomain_related` is the fundamental lemma. Let a continuous algebra and an
ordinary `Interpretation` relate their results whenever their arguments are related, by a
relation `R : ∀ a, V a → W a → Prop`. Then every term has related meanings in environments
related by `Env.LiftRel R`. The
[lazy-language tutorial](../../Examples/Tutorials/ScopedDomains.lean) relates a lazy meaning
with recursion to a call-by-value evaluator this way.

A constructor that returns a function should return `Env.abstraction` of its body's meaning, in
an `ofFun` clause, as the tutorial's `lam` does. `Env.abstraction f` is `Env.bindOne f` with its
proof of continuity stated at its own function. The form matters when the kernel checks an
equation between nested abstractions, such as one whose right side writes each continuous map
`ofFun G (id (α := ωScottContinuous G) k)`. In measurements of Lean's kernel, whose comparison
order no specification fixes, it compares two maps `ofFun F h` by the types of their proofs and
then by their functions. When each proof is stated at its function, the second comparison repeats
the first and the kernel reuses it, so the check takes time linear in the nesting depth. A
composite with `Env.bindOne` unfolds to a structure instead, and the time grows exponentially with
the depth. [`KernelBudget`](../../PolyFunTest/IPFunctor/Scoped/KernelBudget.lean) checks eight
nested abstractions of the tutorial with the kernel's budget lowered to `maxHeartbeats 200`. They
need between 5 and 10, and between 4000 and 5000 through `Env.bindOne`.

[`Scoped.CBVInterpretation`](../../PolyFun/IPFunctor/Scoped/CBVInterpretation.lean) reads a term
call by value in a monad `m`. A `CBVInterpretation σ m V` receives each argument as a computation
of the argument's value from the values of the variables it binds,
`Env V (σ.binders op p) → m (V (σ.sort op p))`. `Term.denoteCBV` folds it, and a variable
returns its value by `pure`. Variables stand for values, never for computations, so the algebra
decides when each argument runs and in which order the effects happen. A language with Kleisli
arrows reads an abstraction as a closure and runs it at each application. Renaming reads the
environment through the renaming (`denoteCBV_rename`). Substituting an arbitrary term for a
variable changes the meaning in general: the term runs at each occurrence of the variable instead
of once, where it is bound.

`Term.denoteCBV_related` is the fundamental lemma of a logical relation between a call-by-value
reading and an ordinary `Interpretation`. It takes a relation `RV` between computed and plain
values, and a relation `RC` between computations and plain values. Suppose that `pure` sends
related values to related computations, and that each head in a set `H` sends related arguments
to related results (`CBVInterpretation.RelatedOn H`). Then every term with `t.heads ⊆ H` has
related meanings in environments related by `Env.LiftRel RV`. A fragment is thus named by the same
notion of used constructors as in `denote_congr_of_heads_subset`, and `RelatedOn.sum` assembles the
relation of a sum from those of its summands. Adequacy of an effectful reading is the instance in
which a computation is related to a value when running it gives a related value.

The lazy and the strict readings are two folds of one syntax layer. `DomainInterpretation` passes
each argument as a continuous function of its bound values, which the algebra may apply, discard,
or take a least fixed point of: a call-by-name reading with recursion and divergence, and no other
effect. `CBVInterpretation` passes each argument as a computation in `m`, which the algebra
sequences: a call-by-value reading with the effects of `m`, and recursion only where `m` provides
it. Each reading has a fundamental lemma against an ordinary `Interpretation`, with environments
related by `Env.LiftRel` (`denoteDomain_related`, `denoteCBV_related`), so a language can relate
both readings to one native evaluator.

The call-by-value reading is defined for binding signatures only. A stacked family reads its value
level through evaluated heads and casts each result along the model's coherence equations
(`Stacked.Model.alg`). A call-by-value counterpart would cast computations `m (V d)` along the
same equations and needs its own fundamental lemma. Its fragment condition would also need the
heads of `ScopedFamily` terms, which `Term.heads` does not cover. No stacked language needs an
effectful reading yet, so these remain unbuilt.

Names in the scoped layer follow one rule. A plain name is an ordinary interpretation and its
fold: `Interpretation` and `Term.denote`, and for stacked families `Model.Interp`, `Model.alg`
and `Model.denote`. `Domain` marks the continuous counterpart, semantics in omega-complete
partial orders: `DomainInterpretation`, `Term.denoteDomain`, `substitutionEnvDomain`,
`Model.DomainInterp`, `Model.domainAlg` and `Model.denoteDomain`. `CBV` marks the call-by-value
counterpart, semantics in a monad: `CBVInterpretation` and `Term.denoteCBV`. The suffix
`Continuous` marks instead the bundled `→𝒄` form of an existing function, such as
`Env.renameContinuous`. `DomainInterpretation` is the binding-signature analogue of
`PFunctor.Resumption.ContinuousAlgebra`, whose fold over resumptions is called `denote`.

Here an algebra is always a signature algebra, which interprets each constructor given its
arguments' meanings. `Interpretation`, `DomainInterpretation` and `CBVInterpretation` are
algebras of a binding signature, and the tutorials' `algebra` definitions are instances of them.
`Model.alg` and `Model.domainAlg` are the `IPFunctor.FoldAlgebra`s that a stacked model's
interpretation induces on the syntax polynomial, the input of `IFreeM.fold`. The ordered monad
algebras of the program logic, such as `MAlgOrdered`, are a different notion: they interpret the
computations of a monad. A `CBVInterpretation` takes values in a monad but is still a signature
algebra: it interprets constructors, not the monad's computations.

[`Scoped.Certificate`](../../PolyFun/IPFunctor/Scoped/Certificate.lean) turns the fundamental
lemma into a `Control.Semantics.Correspondence`. `Term.correspondence` certifies a term
with one free variable, its input, against a native implementation. It needs two more facts.
The representation relates each encoded input to a native representative (`represents`), and a
representative determines its encoded output (`determines`). Totality says that the evaluator
returns the representative of the implementation's result (`total`). When the evaluator returns
it only on some inputs, `Term.correspondsOn_denoteDomain` gives a `CorrespondsOn` there.
`Term.liftFun_denoteDomain` states the fundamental lemma as `Relator.LiftFun`, the premise of
`Correspondence.ofLiftFun`, so a language with function sorts can certify a closed function
term through its relation at function sorts. When the meaning is read back by a decoder,
`Correspondence.ofLiftFunDecode` certifies the decoded meaning, and a native representative of an
output need only fix what each related result decodes to. The lazy-language tutorial certifies a
program against `(· + 2)` and composes it with a decoder into `DomainResult Empty ℕ`. Its
fuel-bounded evaluator unrolls `fix` from bottom and is related to the lazy meaning at every
amount of fuel. It certifies the decoded meaning of a recursive program with `ofLiftFunDecode`,
and each input's native representative carries the fuel for that input.

[`Scoped.Adequacy`](../../PolyFun/IPFunctor/Scoped/Adequacy.lean) relates a continuous meaning to
closed syntax, the generic part of an adequacy proof. A relation
`R : ∀ a, V a → σ.Term [] a → Prop` can describe an operational semantics, for example "the term
evaluates to a value term related to the semantic value". Suppose that each constructor's result
is related to the closed node whenever each argument's meaning is related to the argument closed
by related terms (`DomainInterpretation.RelatedSyntax`). Then
`Term.denoteDomain_relatedSyntax` relates every term's meaning in an environment to the term
closed by a related substitution, and each closed term is related to its own meaning. Each
argument is closed with `Term.instantiate`, which below one binder is `substOne`
(`instantiate_single`). The lazy-language tutorial proves computational adequacy for a
call-by-name evaluator this way. A closed numeric term means `n` exactly when it evaluates to the
numeral `n`, and a closed term means bottom exactly when it does not evaluate.

For a different semantic carrier, `IPFunctor.FoldAlgebra` and `IFreeM.fold` provide
an indexed constructor fold. `fold_rel`, `fold_fusion`, and `fold_unique` separate
constructor reasoning from whole-tree induction. In particular, a lazy language
can fold into **continuous** environment functions; it need not erase continuity
to use the simpler native interpretation API.

`ScopedSignature.Hom` changes sorts, operations, and argument positions together.
Its equations require translated child sorts and binder lists to agree.
`Term.map` uses `IFreeM.reindex`; `fold_reindex` relates interpretation before and
after this change. `Term.map_node` gives the translated children under their binders.
`Term.map_rename` and `Term.map_subst` commute translation with renaming and with
capture-avoiding substitution. `Substitution.map` translates each image at its original binding
position. Sort maps may identify different sorts: variable positions remain distinct. This supports type instantiation of a suitable signature, but
does not itself supply a language's type-quantifier syntax or constraints.

The [scoped-program tutorial](../../Examples/Tutorials/ScopedPrograms.lean)
contains arithmetic, functions, lexical lets, and a bounded loop whose body is
stored once. Its let-elimination proof uses generic fold fusion and substitution
correctness. Let elimination leaves no let under any binder (`heads_eliminateLets`), so the
program it returns means the same under every interpretation of `let`
(`eliminateLets_denote_of_agree`). [Ordinary-import checks](../../PolyFunTest/ModuleAPI/Scoped.lean)
exercise capture avoidance, noninjective sort translation, and the environment laws
shared by renamings and substitutions. [`Uses`](../../PolyFunTest/IPFunctor/Scoped/Uses.lean)
decides which heads concrete programs use, and shows a program that reads a tape position
changing its meaning when the tape does.

The [effectful-language tutorial](../../Examples/Tutorials/ScopedEffects.lean) adds an oracle
query to the scoped-program language as the second summand of a sum. Its call-by-value reading is
a free program over the oracle. Running the program with the handler that answers by a function
`f` gives the ordinary reading that answers by `f` (`run_denoteCBV`). A term that uses no query
gives the same answer under every handler (`run_denoteCBV_of_heads`), and each embedded
scoped-program expression is such a term (`run_denoteCBV_inl`). The regression module
[`CBVInterpretation`](../../PolyFunTest/IPFunctor/Scoped/CBVInterpretation.lean) reads a language
with a logging operation in a state monad. It checks that the algebra fixes the order of effects.
A let runs its bound term once, and substituting the term runs it at each occurrence. A term that
writes to the log lies outside the fragment in which the log is unchanged.
[`Sum`](../../PolyFunTest/IPFunctor/Scoped/Sum.lean) checks the embeddings and the heads of the
tutorial's language.

The cost language D (`PolyFun/IPFunctor/Scoped/CostD/`) is a call-by-value language built this way:
a sum of a core signature (functions, `letE`, `seq`, literals, primitive operations, pairs, sums
and a bounded `iter`) and one `query` constructor for each operation of an effect signature. Its
ground types and primitive operations are a parameter (`Ground`). A primitive operation and a
call take an argument of a first-order arity (`FOTy`: ground codes combined by unit, products and
sums) and return a value of one. A primitive can therefore combine two computed values, and a
primitive into `sum unit unit` gives `case` a value to branch on. Arities have no function type,
so the data of an arity (`FOTy.den`) is built from ground values by pairs and tagged values. The
interface of the calls, `Effect.toPFunctor`, stays a sum of monomials, one for each operation,
whose positions and directions are the data of its arities. Operations of one ground argument
and a ground result are the special case `base g` to `base h`, built by `Ground.ofBase` and
`Effect.ofBase`, with prices from `Price.ofBase`. A statement about every operation of such
a ground follows from the statement at its ground operations (`Ground.BasePrim.elim`). The
regression [`FirstOrderArity`](../../PolyFunTest/IPFunctor/Scoped/CostD/FirstOrderArity.lean)
subtracts a pair, branches on a zero test, charges a call at a pair, and checks
`Ground.ofBase`. One call-by-value algebra, `cbv`, reads D in a `Runner`, which says how
a call runs and how a step is recorded. The evaluator `Tm.eval` records a tick at
each application, `letE`, `seq`, branch, round of `iter` and primitive operation, and
returns a free program over the calls and the ticks (`Ticked`). The denotation `Tm.den`
records nothing. The price of a step and of each primitive operation at the data of its
argument are fields of `Price`, so the library fixes neither. `Tm.cost` is the worst-case cost
(`PFunctor.FreeM.cost`) of the evaluation, over the answers of the calls. Erasing the ticks of the
evaluator gives the denotation: up to a logical relation at function types (`Tm.eval_erase_rel`),
and as an equation at a ground type (`Tm.erase_eval`) and at every type without a function type
(`Tm.erase_eval_of_firstOrder`). The cost counts steps of this evaluator. It
is not a bound on the time of a machine, which also depends on the size of the values a step
handles.

A first-order value (`FOVal`, `CostD/FirstOrderValue.lean`) is a value of D at a type without
function types, with no interface: a ground value, the unit, a natural number, a pair or a sum. An
environment of first-order values is a tuple, the nearest variable first (`FOEnv`). A step class
represents first-order values from representations of their leaves (`LeafRepr`), and at a fixed
type the size of a value and its largest leaf bound each other polynomially.
The data of an arity has the structural representation `LeafRepr.data`: a ground code by its
representation, a pair and a tagged value by the product and sum of the step class, and the unit by
`ρ.unit`. Converting between that representation and the one of first-order values is admissible,
so a primitive or a call needs to be admissible only at the representation of its arities.
`CostD/CompileBridge.lean` relates the evaluator to the denotation where a compilation needs it.
The two have the same first-order results (`Tm.map_toFO_erase_eval`), so a demonic postcondition
on those results holds of one exactly when it holds of the other
(`Tm.wpFold_demonicUnder_eval_iff`). Without ticks a loop is `Nat.iterateM` of its body, and a
budget pays for a tick or a call and leaves the rest to the program that follows.

`CostD/Semantics.lean` and `CostD/Unfold.lean` unfold the evaluator and the denotation at each
constructor of the first-order fragment (`Tm.eval_letE`, `Tm.den_letE` and their siblings); without
ticks the denotation of a loop is `Nat.iterateM` of its body (`Tm.den_iterLam`).
`CostD/LeafBound.lean` bounds the leaves of what the evaluator computes. When prices cover the
largest leaf of each primitive's result and call charges cover the largest leaf of each allowed
answer (`LeafRepr.leafMaxData`), up to a constant for each primitive and each operation, a
first-order term has a constant `L` such that, within a budget `b`, every result has leaves no
larger than the largest of the environment's leaves and `L + b` (`Tm.FirstOrder.exists_leafMax_le`).
The bound holds at every round of an `iter`, whatever the count, because duplication does not grow
a leaf.

`CostD/TimedSim.lean` relates a ticked program over `P` to one over `Q`: `TimedSim l q q' R K n x t`
says the target `t` calls the image of each call of the source `x` along the lens `l`, in the same
order, with leaves related by `R`, and charges on every path at most `n` plus `K` times those of `x`.
The relation is how a bound on one program transfers to its translation (`TimedSim.cost_le`, closed
under bind by `TimedSim.bind`), and the erased programs, with their interpretations by a handler,
agree (`TimedSim.freeRel_erase`, `TimedSim.liftM_erase`).

`TimedSim.trans` chains two simulations with the same intermediate program and price
function. If the first bounds cost by `n + K • T` and the second by
`m + J • T`, the composite has allowance `m + J • n` and factor `J * K`.
The second lens maps each answer back to the intermediate answer that selects the first
continuation. This preserves the order of calls even when the next call depends on that
answer. The composite inherits `cost_le` and `freeRel_erase`. Its relation on the leaves is
`Relation.Comp R S`, which `TimedSim.imp` weakens to a relation of your choice. For function graphs,
`liftM_erase` then gives agreement of the erased programs under any handler into a lawful monad.

`CostD/Uses.lean` collects the operations a term calls (`Tm.queries`) and the primitives it applies
(`Tm.prims`). A term calls finitely many operations (`Tm.queries_finite`). The arguments of each
constructor of D form a `Fintype` (`Tm.instFintypeArg`, in the same file), so the Boolean tests of
`Scoped/Uses.lean`, such as `Term.headsSubsetB`, decide by evaluation which operations a term calls.
In `CostD/Restrict.lean`, over the signature `E.restrict K` of the operations in `K`, a term whose
calls are in `K` is the same term (`Tm.restrict`), and it stays first order. Relabelling the calls
of the restricted term along the inclusion `E.inclLens K` relates its readings to those of the term,
by a logical relation along the lens (`Tm.restrict_rel`); at a ground type the denotations and the
evaluations are equal (`Tm.den_restrict`, `Tm.eval_restrict`), and so are the costs, with the call
charges and the allowed answers read through the inclusion (`Tm.costUnder_eval_restrict`).

`Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` (`CostD/Compile.lean`) is the bridge to
machines. Take a fixed term in the first-order fragment (`Tm.FirstOrder`: no application,
abstraction only as the body of an `iter`), and a step class that represents the leaves of its
values, with counters whose sizes are monotone in the count, as unary and binary counters are, and
admits the primitives the term applies (`Tm.prims`), its calls and their answers, each at the
structural representations of its arities. If each count is at most its size or a step costs at
least one, the prices cover the largest leaf of the result of each primitive the term applies and
the call charges the largest leaf of each allowed answer, up to a constant for each primitive and
each operation, and the cost over the allowed answers is polynomial, then the term's denotation has
a polynomial run with silent calls on every input (`IsPolyRealizableWithSilentOn` at `Set.univ`).
The run places its own silent calls; its rounds need not follow the ticks of the evaluation. Prices
must cover the leaves of results, not their growth, because duplication is free. The input and the
result of the term have ground codes; a value of a product or a sum inside the term is a tuple of
leaves, which the run holds in the structural representation. The proof is an induction on the
first-order fragment (`Tm.FirstOrder.isPolyRealizableWithSilentOn`, in the same file): in any
first-order context, and for any polynomial budget on the environments, the denotation read on
first-order values has a polynomial run with silent calls on the environments whose evaluation stays
within the budget. The run follows the denotation by the rules of `IsPolyRealizableWithSilentOn`,
and the budget of each part comes from that of the whole along the evaluator. A loop's invariant is
the budget on its remaining rounds with the leaf bound on its state. Its rounds are bounded by the
size of its count when each count is at most its size, and otherwise by the cost of the rounds left,
which each round lowers by its step (`wpFold_costUnder_iterT_succ`). The theorem's docstring names,
for each hypothesis, the construction that uses it or a term that breaks without it. With counters
whose size does not bound the count, `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` is false
without the step price
([`CompileCounterexample`](../../PolyFunTest/IPFunctor/Scoped/CostD/CompileCounterexample.lean)),
and so is the statement whose machine runs the evaluation with each tick a visible step, already for
a term that makes no calls. With binary counters the step price makes a loop over the counter cost
at least the count, so, by an argument about the statement rather than a theorem, a term with a
polynomial cost reaches no such loop and its result does not depend on the counter. At
`StepClass.multiTapePolyTime` the hypotheses hold together for a loop that calls once in every round
([`CostDCompile`](../../PolyFunFrontier/PolyFunFrontierTest/CostDCompile.lean)).

In `PolyFunFrontier`, `isPPTOn_den_of_costUnder_le`
([`CostD/Realization`](../../PolyFunFrontier/PolyFunFrontier/IPFunctor/Scoped/CostD/Realization.lean))
applies `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` at that step class. The encodings of
the ground codes extend to the data of every arity by `encPair` and `encSum`, the product and sum of
the step class, and `encUnit`, the unit of the leaf representation (`encData`). The theorem takes a
fixed first-order term whose primitives run in polynomial time at these encodings, whose counts are
at most the lengths of their encodings or whose step costs at least one, and whose prices and call
charges cover the lengths of encoded results and answers up to constants, with its counter in any
encoding that meets `StepClass.IsNatRep`, unary or binary. A leaf is at most as long as the encoding
of the data that holds it, so these hypotheses give those of
`Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le`. The hypotheses on primitives hold only at the
primitives the term applies. If the term's cost over the handler's answers, the ticks plus the call
charges, is polynomial, the term is strict PPT once run through a handler that is strict PPT at each
operation the term calls. The signature may have infinitely many operations, so the proof restricts
the term to the finitely many it calls (`Tm.restrict`). It moves the cost and the denotation along
the inclusion (`Tm.costUnder_eval_restrict`, `Tm.den_restrict`), and builds the handler certificate
of the restricted signature from the certificates of its operations. The hypotheses hold together,
with unary counters, for a loop that copies with free steps, a loop that calls, and a loop that
appends to its state, so the leaf bound is met at a state that grows. With binary counters a
polynomial cost bounds the rounds of every loop by a polynomial in the number of digits of the
input, so, by an argument about the statement rather than a theorem, only a term whose result does
not depend on its counter meets them, such as reversal of the input word. Addition, subtraction and
multiplication from `num × num`, each priced by the binary lengths of the two numbers, meet them too
([`CostDArith`](../../PolyFunFrontier/PolyFunFrontierTest/CostDArith.lean)): applied to the two
numbers of the input pair, as an addition of a product and a difference computed in the term, and in
a `case` on a test for zero into `unit + unit`. In the same file a loop of Fibonacci steps meets the
hypotheses with unary counters. Exponentiation with a unary exponent runs in polynomial time and
meets the other hypotheses, but fails the price hypothesis at the lengths of its arguments.

`CostD/TimeAdm.lean` ports time admissibility from CatCrypt-core. A Kleisli arrow between the data
of two first-order arities is admissible at time `n` (`TimeAdm π q allows n f`) when a term of the
first-order fragment in a context of one variable realizes it (`TimeRealizer`): its evaluation
costs at most the constant `n` at every input, over the answers `allows` admits, and its
denotation, read back as data, is the arrow. `SizedTimeAdm` also bounds the number of nodes of the
term (`Term.nodeCount`). CatCrypt-core's realizer is a closed term of function type; the closure
`λx. body` of a realizer here costs one step more when applied
(`TimeRealizer.costUnder_applyLam_le`). The graded laws hold with a bound `k` on the step price:
`pure` at time `0` and size `1`, Kleisli composition at `n + k + m` and size `s + t + 1`, and the
coproduct at `max n m + k` and size `s + t + 4`. Time adds under sequencing and takes the maximum
under branching, while size adds under both. The module docstring lists the differences from
CatCrypt-core: prices and call charges are parameters, the cost is taken over allowed answers, the
meaning is the denotation before a handler runs it, and a literal counts as one node.
[`TimeAdm`](../../PolyFunTest/IPFunctor/Scoped/CostD/TimeAdm.lean) shows that the step in the grade
of a composite is attained, and that the loops `iter k (λ s. s) x`, one for each literal `k`, are
realizers at the times `k` with no single time for all of them.

`CostD/TimeAdmGrading.lean` states these laws as
[cost gradings](../../PolyFun/Complexity/CostGrading/Basic.lean) of the category `DKleisli B E`,
whose arrows are the Kleisli arrows between the data of first-order arities. `timeAdmGrading` has
unit `0` and overhead `k`. `sizedTimeAdmGrading` grades by pairs of a time and a number of nodes,
with unit `(0, 1)` and overhead `(k, 1)`. The node counts of a coproduct add, so the coproduct laws
are lemmas beside the gradings. Forgetting the number of nodes (`forgetSize`) is a change of cost
model that is both lax and oplax.

`CostD/GradedTimeAdm.lean` grades realizers by functions of the size of the input. A grade is
a size-relative grade (`Complexity.SizeGrade ℕ`, from CatCrypt-core): a time and a size, both
monotone functions `ℕ → ℕ`. A realizer at the grade `g` (`GradedRealizer sz π q allows g f`) costs at most
`g.time (sz a x)` at an input `x`, and each result of `f x` along the allowed answers has size at
most `g.size (sz a x)`. The sizing `sz` of first-order data is a parameter, since a ground type has
no length until an encoding is chosen. The grades form an additive monoid that is not commutative,
with a diagrammatic sum: `g₁ + g₂` runs `g₁` first, so
`(g₁ + g₂).time n = g₁.time n + g₂.time (g₁.size n)` and `(g₁ + g₂).size n = g₂.size (g₁.size n)`.
The unit `0` has time `0` and size the identity.

The laws of `GradedRealizer` hold with a bound `k` on the step price. `pure` is at `0`, and Kleisli
composition at `g₁ + step k + g₂`. The coproduct is at `SizeGrade.case k g₁ g₂`, the larger time
plus `k` and the larger size plus one, for a sizing in which the tag of a sum adds at most one
(`IsSumSize`). With free steps the composite is at `g₁ + g₂`, so the arrows admissible at each grade
form a category graded by the monoid. A positive step price leaves the composite `g₁ + step k + g₂`
without a unit (`SizeGrade.add_step_ne_zero`). A step commutes with every grade
(`SizeGrade.add_step_comm`), so `gradedTimeAdmGrading sz` in `CostD/TimeAdmGrading.lean` is a cost
grading by `SizeGrade ℕ` with unit `0` and overhead `step k`; its coproduct law is the lemma
`gradedTimeAdmGrading_mapSum`.
[`GradedTimeAdm`](../../PolyFunTest/IPFunctor/Scoped/CostD/GradedTimeAdm.lean) doubles a word twice.
The composite costs exactly its grade, while composing the times at the size of the input, without
the size of the first result, gives less than the cost at every non-empty word. The same file shows
that the step in the grade of a coproduct is attained.

In `PolyFunFrontier`, `TimeRealizer.isPPTOn` (in `CostD/Realization`) weakens the term of a realizer
between ground codes to the context `[.nat, .base gIn]`, where it ignores the counter, and applies
`isPPTOn_den_of_costUnder_le` with unary counters and the constant bound `n`. An arrow admissible at
a constant time is therefore strict PPT once handled, under that theorem's hypotheses on the
primitives the realizer applies and the operations it calls, when its cost is taken over answers
that include those the handler can give (`TimeAdm.isPPTOn` takes the hypotheses at every primitive
and operation). With the price and call hypotheses, a constant time bounds the length of what each
primitive and call returns, so the result of such an arrow is its input or has length at most a
constant. CatCrypt-core's polynomial-time families, which are not ported, choose one term for each
value of a parameter. Each member that meets the hypotheses is strict PPT at its own constant time,
so the family is non-uniform; it is uniform, one strict PPT machine that reads the parameter, when
one term reads the parameter as its counter, the form of `isPPTOn_den_of_costUnder_le`. No theorem
relates the families to `IsPPTOn`.
[`CostDTimeAdm`](../../PolyFunFrontier/PolyFunFrontierTest/CostDTimeAdm.lean) certifies an arrow
that applies a primitive and the composite that `TimeRealizer.bind` builds from it, and shows that
the one loop `iter n (λ s. s) x` over its counter is strict PPT with unary counters.

At a grade in the size of the input, `GradedRealizer.isPPTOn` (in the same frontier module) reads a
realizer between ground codes the same way, with data sized by the length of its encoding
(`encSize`) and the bound `g.time` at the length of the encoded input. When `g.time` is
polynomially bounded, the handled arrow is strict PPT under the same hypotheses. The time of the
grade grows with the input, so the price and call hypotheses do not bound the results by a
constant. Composite grades of polynomial grades are polynomial
(`SizeGrade.polynomiallyBounded_add_time`). One graded realizer is one term, so a family whose
parameter is part of the input is uniform. A family with one term for each value of the
parameter, as in CatCrypt-core, stays non-uniform at these grades.
[`CostDGradedTimeAdm`](../../PolyFunFrontier/PolyFunFrontierTest/CostDGradedTimeAdm.lean) certifies
doubling a word, whose results are twice as long as its inputs, and doubling twice at the grade of
the law of sequencing.

## Binders that change parameter contexts

[`ScopedFamily W S`](../../PolyFun/IPFunctor/Scoped/Family.lean) lets each child
enter its own parameter context `w : W`, reindex old value sorts `S w`, and
bind new values. A judgment contains the parameter context, the local value
context, and the result sort. Terms remain `IFreeM` trees. This supports type
or numeric quantifiers without representing syntax as a callback that builds a
different term for each instantiation.

The field `ambient` says how a child sees the ambient value context. A child that stays in
its parent's parameter context can `keep` that context. Its ambient context is then `Γ`
itself, definitionally, so ambient variables keep their sorts and a denotation passes its
environment unchanged. A child that changes parameter context moves each ambient sort along
a `map`. `ScopedFamily.reindex σ op p` is the resulting sort map. At a child,
`Ambient.context`, `Ambient.var`, `Ambient.env` and `Ambient.mapRenaming` replace `List.map`,
`ScopedVar.map`, `Env.reindex` and `Renaming.map`. Each of their laws reduces to the
`List.map` law at `map`.

[`ScopedFamily.Hom`](../../PolyFun/IPFunctor/Scoped/FamilyMap.lean) describes a
parameter transformation by constructor-local equations. It checks how the
parameter map lifts at every child, including compatibility with old variable
sorts, new binder lists, and result sorts. `Term.map` assembles these equations
into an [`IPFunctor.Traversal`](../../PolyFun/IPFunctor/Free/Traversal.lean).
`Term.map_node` exposes the lifted child maps and their context transports;
`Term.map_rename` proves that mapping parameters commutes with value renaming.
`Hom.comp` composes the constructor translations and their lifted parameter
maps. `Term.map_map` identifies successive maps with this composite after
normalizing the mapped context's two `List.map` applications.
`Hom.identity` transports between equal parameter contexts; `Term.map_identity`
normalizes an identity map in one context, and `Term.map_identity_heq` handles
distinct but provably equal parameter contexts.
`IFreeM.traverse_comp` fuses traversals; `IFreeM.traverse_identity` accepts any
equality witness between its source and target judgments and returns the
transported tree. `Term.fold_map_rel` lifts local semantic
compatibility to all family terms. A language must still prove that compatibility
for its own constructor algebra. `Term.cast` normalizes contexts and result sorts.
Its self-transport simplifier accepts arbitrary equality proofs, while
`Term.cast_heq` compares terms across potentially different contexts and sorts.

[`Scoped.Transport`](../../PolyFun/IPFunctor/Scoped/Transport.lean) defines
`Env.reindex f`, which moves an environment of `Γ` to `Γ.map f` by its original
binding positions. No injectivity assumption is required: two parameters can
instantiate to the same type without merging their bindings. `Renaming.map` and
`Substitution.map` are instances of `Env.reindex`, and `Substitution.reindex` is an instance
of `Ambient.env`.
Value renaming has identity and composition laws. The
[`family substitution API`](../../PolyFun/IPFunctor/Scoped/FamilySubstitution.lean)
requires a language action for reindexing substitution images when entering a
new parameter context. `ReindexAction.Lawful` states variable preservation and
compatibility with value renaming and substitution. The public laws include
`subst_id`, `subst_rename`, `rename_subst`, and `subst_subst`; individual theorems
require only the compatibility they use. `substOne` and `substOne_subst_lift`
support beta reduction and closing a term below a fresh binder. A language must
establish these action laws; they do not follow from arbitrary `ReindexAction`
data. Semantic substitution additionally requires interpretation preservation.

[`FamilyMapSubstitution`](../../PolyFun/IPFunctor/Scoped/FamilyMapSubstitution.lean)
relates these operations. `Hom.PreservesReindex` asks for a commuting square
between a translation and the source/target parameter actions at each child.
Its `preservesSubstitution` theorem handles positional lookup and binder lifting;
`Term.map_subst` then commutes the translation with simultaneous substitution.
This does not assume injectivity of sort maps or preservation of an interpretation.
`Substitution.cast` accepts arbitrary context equalities, and its `cast_heq`
simplifier also covers contexts that are only propositionally equal.

The [constant-family adapter](../../PolyFun/IPFunctor/Scoped/ConstantFamily.lean)
provides both proved round trips to the existing `ScopedSignature` API. Every child keeps
its ambient context, so the two polynomials agree definitionally.
[`FamilySize`](../../PolyFun/IPFunctor/Scoped/FamilySize.lean) counts nodes when
every constructor has finitely many children. The count excludes head payloads
and measures neither execution cost nor the size of a semantic value.

[`Scoped.Domain`](../../PolyFun/IPFunctor/Scoped/Domain.lean) orders environments
pointwise when every value type is an omega-complete partial order, such as a family
of `DomainResult` computations. Extension, append, renaming and `Env.map` are
continuous maps. `ωScottContinuous_cons` and `ωScottContinuous_single` let
`fun_prop` prove continuity through extension. `Env.bindOne` turns the meaning of an
argument that binds one variable into a continuous function of that variable.
`Env.abstraction` is the same map, written so that the kernel compares nested abstractions in
linear time.
`Env.map` applies a family of continuous maps along a sort map. `Env.transport` is
its instance for an equation of bundled
[`PointedDomain`](../../PolyFun/Control/Domain/Pointed.lean) carriers. With bottom
at every sort, `Env.fixGroup` ties a finite heterogeneous group with one least fixed
point; its unfolding and leastness laws apply to the whole environment. Environment
renaming commutes with extension, append, and `Env.map`. Consecutive maps compose at
each original binding position. `fixGroup_rename` handles ambient value renaming,
and `fixGroup_fusion` transports recursion through a strict continuous map that
commutes with whole-group unfolding.

[`Scoped.EnvRelation`](../../PolyFun/IPFunctor/Scoped/EnvRelation.lean) defines
`Env.Forall₂`, which relates two environments by binding position for any family of
relations and assumes no order on the values. `Env.LiftRel` is the form for two environments
of one context and a relation indexed by one sort. It is preserved by extension, append
and assembly, and by positional reindexing on either side (`Forall₂.reindex_left` and
`Forall₂.reindex_right`). `Env.Pointwise` is its instance for heterogeneous equality.
[`Scoped.DomainRelation`](../../PolyFun/IPFunctor/Scoped/DomainRelation.lean) derives
preservation by `Env.map` from the reindexing laws. Its `fixGroup_forall₂` carries a relation that is
admissible at corresponding sorts through a recursive group. Language-specific
errors and quantifier stages remain outside this generic layer.

The [polymorphic tutorial](../../Examples/Tutorials/ScopedFamily.lean) constructs
a finite identity under a type binder and proves erasure preservation for every
parameter renaming using `fold_map_rel`. It also demonstrates an ambient value
remaining free below a type binder and a value binder. Its `reindexAction` is the
identity at children that keep their context and parameter renaming below a type
binder, and it satisfies the whole substitution algebra. It has no Cryptol or cryptography
dependency. The separate documentation consumer applies `erase_parameters` and
`parameters_rename` through ordinary imports.
[Public API checks](../../PolyFunTest/ModuleAPI/ScopedFamily.lean) substitute a lambda
below both binder kinds with this `reindexAction` and compare the exact term.

## Two-level binding families

[`ScopedSignature.Stacked τ k₀ H`](../../PolyFun/IPFunctor/Scoped/Stacked.lean) describes a
value-level language whose parameter contexts are the contexts of a type-level signature `τ`.
Its sorts are type-level terms of one kind `k₀`. A head is a shape from `H` together with
annotations: type-level terms, one per slot, each under its own type binders. A checked head
`Stacked.Op Θ s` stores its annotations and the proof that they compute the result sort `s`. It
also stores the side condition `WF`, which can carry the evidence of a coercion between two
types. The language gives the value binders, child sorts and result sort of each shape as
functions of the annotations, with one substitution equation for each.

From these equations, `toFamily`, `paramHom` (type-parameter substitution as a
`ScopedFamily.Hom`), `reindexAction` and `reindexAction_lawful` are derived once. So
`Stacked.subst_subst`, `Stacked.map_subst` and `Stacked.substOne_subst_lift` hold for every
stacked family. A child that binds no type parameter keeps its parent's value context
(`Stacked.enter [] = .keep`). A child below type binders weakens each ambient sort by
`Substitution.weakenMany`, which agrees with `Term.weaken` below one binder. `Stacked.node`
builds a node whose result sort is computed from its head, so the check is definitional.

Two-child type formers do not commute with substitution definitionally: their children are
selected by a match on the child index. Where a substituted type meets a type written
independently, as after an instantiation, a language uses a coercion head. Its side condition
`WF` carries the evidence that the two types agree in the sense the language chooses.

The [vectors tutorial](../../Examples/Tutorials/ScopedVectors.lean) builds size-indexed vectors
this way. Applications take terms in the ambient context with no coercion. A coercion's side
condition compares the shapes of the two evaluated types, with their lengths erased, at every
assignment. Its evidence is therefore `rfl` for any two vector types with one entry shape, such
as `[m + n]nat` and `[n + m]nat`, but also `[1]nat` and `[1000]nat`; no size arithmetic is
checked.

[`Scoped.StackedInterpretation`](../../PolyFun/IPFunctor/Scoped/StackedInterpretation.lean)
interprets a stacked family through evaluated heads. A `Stacked.Model` gives the type-level
interpretation `tyAlg`, value-level typing rules on evaluated annotations (`bindersV`, `sortV`,
`resultV`) and a value-level side condition `WFV`, with one coherence equation per rule in the
type-level meanings. The names follow the signature level: `Model.Interp V` is an ordinary
interpretation and `Model.denote` its fold, while `Model.DomainInterp D` is a continuous one,
over an unbundled family of omega-complete partial orders, and `Model.denoteDomain` its fold.
Both see a head only through its evaluated annotations and receive each child as a function
of the child's type arguments and fresh value binders. Two theorems need no proof for any
individual head:

- `Model.denoteDomain_map` and `denoteDomain_map_closed`: substituting type parameters in the
  syntax and then taking the meaning agrees with taking the meaning at the evaluated
  assignment;
- `Model.denoteDomain_related`: if a continuous and an ordinary interpretation are related by
  `DomainInterp.Related R` at every evaluated head, then every term has related meanings at
  every type assignment, in environments related by `Env.LiftRel`.

A coercion's carrier equation is stated in `WFV`, and the coercion's interpretation casts
there with `ContinuousHom.ofEq`; the relation of `denoteDomain_related` needs no other
invariance. `denote_stackedNode` and `denoteDomain_stackedNode` state one step of a meaning.
A large meaning is better computed by rewriting with them than by one `rfl` through several
instantiations.

The stacked meanings have no value-level renaming or substitution laws, which
`Term.denoteDomain` has at the signature level, and the ordinary fold `Model.denote` has no
counterpart of `denoteDomain_map`.

Spell value contexts in theorems about meanings as `τ.Term Θ k₀`, the spelling the generic
lemmas use. The vectors tutorial's `repSeven_three` states `denoteDomain_map_closed` for
`repSeven`, an application of a coerced instantiation. Defined with its value context written
through the tutorial's abbreviation, as `[] : List (TyTerm [.size] .scheme)`, the same
statement exceeds the default heartbeats: the elaborator unfolds both meanings instead of first
identifying the two spellings of the context. With the generic spelling it checks at once.
Smaller terms check with either spelling, because the cost is that of evaluating the meanings.

The [vectors tutorial](../../Examples/Tutorials/ScopedVectors.lean) relates a lazy call-by-name
meaning to a total evaluator with `denoteDomain_related`, and instantiates a size with
`denoteDomain_map_closed`.

`Stacked.Model.correspondence` certifies a term with one free value variable at a type
assignment, under the premises of `Term.correspondence`. A total evaluator can be its own
implementation, so its totality premise holds by definition. The vectors tutorial encodes numbers
and vectors of data faithfully and so certifies every term with one data input at every size
assignment (`certifiedEvaluator`).

## Importing typed syntax

`Scoped/Import` lets a frontend for an external language add typed terms of a binding signature
or a stacked family through the kernel, and have the kernel accept each one against its source.
The frontend decodes its source into a mirror type, elaborates each declaration in meta code into
a `Tree`, and names an erasure `erase : Term → Mirror`, an exposed fold. For each declaration `d`,
`importDecls` adds:

- `d`, the quoted term, as an exposed definition, whose type the kernel checks;
- the frontend's auxiliary definitions of `d` (`Extra`), such as its source or its meaning,
  exposed, and compiled when `Extra.compile` holds, `noncomputable` otherwise;
- `d.accepted : erase d = src`, by `Eq.refl` (the default) or by evaluating a `Decidable`
  instance, which the kernel decides;
- the frontend's equation lemmas, each by `Eq.refl`, with right sides written without syntax;
- the frontend's other theorems about `d` (`ExtraTheorem`), each with a proof term the frontend
  assembles in meta code. Only the kernel checks it, so the frontend can submit a proof whose
  elaboration from source would exceed the budget.

The driver prepares a declaration's steps before it adds any of them, so the elaborator cannot
infer the type of a declaration's own auxiliary definitions. An equation whose left side is one of
them, possibly applied, takes that definition's `Extra.type` instead; given the type, `reflDecl`
reads nothing from the environment. `theoremDecl` reads nothing from it either, so a theorem's
statement and proof can name the declaration and its auxiliary definitions.

Bundle declarations (`BundleDecl`), such as a table the acceptance theorems mention, come before
the first declaration.

A frontend can name, for each declaration it generates, the environment linters that skip it:
`Elaborated.nolint` for the term, `Extra.nolint` and `ExtraTheorem.nolint`, and
`Elaborated.equationNolint` for the equation lemmas. The driver marks the declaration
`@[nolint …]` in the step that adds it, so a rollback removes the mark with the declaration. The
marks are for findings that hold by construction, such as a name that the source language
dictates. A hand-written declaration keeps every linter.

[`Import/Quote.lean`](../../PolyFun/IPFunctor/Scoped/Import/Quote.lean) turns a `Tree` into a
term. A node carries a `Head` of the frontend's table, usually `Head.const` of a smart
constructor. The quoter keeps scopes and writes variables, with every implicit argument
explicit. A child that enters type binders replaces the parameters and weakens the ambient sorts,
as `Stacked.enter` does. `Syntax.ofSignature` and `Syntax.ofStacked` cover both levels of a
stacked family, so annotations and terms use one quoter. The elaborator never compares
value-level types, so a mistake in a head table is a kernel type mismatch.

[`Import/Submit.lean`](../../PolyFun/IPFunctor/Scoped/Import/Submit.lean) is the only place that
adds declarations. In the import machinery and its tests, `check-modules.sh` rejects any other file
that names `addDecl`, `addDeclCore`, `addDeclWithoutChecking`, `addAndCompile`, `mkAuxLemma`,
`mkAuxTheorem`, `mkAuxDefinition` or `mkAuxDefinitionFor`. The match is textual, so a declaration
added by another route, such as elaborating a command, is outside it.
`submit` runs the kernel check synchronously, with `debug.skipKernelTC` off, within a positive
`Budget` of heartbeats, at most the ambient `maxHeartbeats` when that is positive, and compiles a
definition that should be compiled in the same synchronous step; it returns the compilation's
time, so that `Config.report` gives it apart from the kernel's. When the kernel rejects a
declaration, `addDecl` keeps its statement as an axiom, even when the error is caught or
swallowed by `#guard_msgs`. `atomically`, the machinery's only handler, restores the environment
and rethrows, also after a heartbeat or recursion-depth limit, which an ordinary `try` does not
catch. [`Import/Driver.lean`](../../PolyFun/IPFunctor/Scoped/Import/Driver.lean) runs a frontend
in commit mode, `atomically` over the whole import. Any failure restores the environment from
before the import: a kernel rejection, a compilation error, a frontend error or a resource limit.
None of the import's declarations, compiled code or fallback axioms remain; messages logged before
the failure do. Check mode adds and compiles nothing; it checks every step against an
accumulating kernel environment and reports each declaration's verdict. Rejection tests use check
mode.

The kernel's allocations count against the elaborator's heartbeats, which accumulate over a
command. The driver therefore runs each declaration, its elaboration included, `withBudget`: a
fresh heartbeat count with the import's budget as its limit. A bundle whose declarations each fit
the budget imports in one command, however many it has.

**Trust.** The kernel checks that each imported term has the type the frontend declares and that
each theorem is proved. It does not check that these statements say what the import should
establish: the frontend chooses them, and they are trusted. The trusted part of a frontend is
its declared type of each term, its auxiliary definitions, such as a declaration's `source`, the
two sides of each acceptance theorem, and the statements of its equation lemmas and other
theorems; the decoder from the external file to the mirror; the mirror's `ToExpr` instances,
which write the source as a term; and the exposed erasure. The source side of an acceptance
theorem must come from the decoded file, not from the term. Only the `Tree` quoted into the term
is untrusted: a mistake in it is a kernel type mismatch or a failed acceptance theorem.

Never set `debug.skipKernelTC` where imported declarations are accepted. With it set,
`addDecl` admits a declaration unchecked, and the declaration depends on no axiom, so neither
`#print axioms` nor the axiom sweep can see it. `submit` overrides the option for its own checks.
The kernel's heartbeats bound allocations, not time, so a budget is a deterministic regression
guard rather than a time limit; report times with `Config.report`.

Kernel acceptance unfolds only exposed bodies: the erasure, and for acceptance by `decide` the
mirror's derived decidable equality. Meta code that builds mirror values needs `public meta
import` of the mirror's module. Lake does not track the JSON files a frontend reads; declare them
with an `input_file` or `input_dir` target in the library's `needs` when they change between
builds.

[`Import/Json.lean`](../../PolyFun/IPFunctor/Scoped/Import/Json.lean) gives a frontend located
errors and a JSON decoder. A `Located` error has a `Location`: an origin, such as a file or a
declaration, and the path from there to the offending value. It renders as
`origin at a/b/c: message`. `JsonM σ` decodes with a state `σ`. Its combinators add to the path as
they descend: `field` adds its key, and `elems` and `pair` add the position `[i]` of each element.
`variant` reads a constructor written as a string or as an object with one field, and `unknown`
refuses one that the decoder does not know, with or without an argument. `checkHeader` checks the
format and version an input declares and reads its provenance fields. An elaborator keeps a
`Location` as it descends (`Location.into`) and fails at it (`Location.fail`, or `Location.check`
around a translation step), so decoding and elaboration errors point into the source with the same
segments.

[`Import/Registry.lean`](../../PolyFun/IPFunctor/Scoped/Import/Registry.lean) makes a prefix a
registry. An import under `P` declares `P.manifest : Import.Manifest`, which records its input's
format, version, provenance pairs and fingerprint, and records each frontend setting that shapes
its declarations as `P.settings.k`. `Registry.plan` runs before the import adds anything. It
refuses another input under `P`, a setting other than the recorded one, a declaration that would
take the name of a bundle declaration, and an existing name that is not this import's declaration,
as a witness constant such as its `source` shows. It skips the declarations of the same input that
exist already, so importing the same input again adds nothing, and an import that reaches more of
it adds the rest. On reuse, `Registry.bundle` gives the bundle declarations whose names do not
exist yet, such as a table entry that only the later import reaches. `Select` chooses declarations
by name, such as those that get equation lemmas, and refuses a name in `only` or `except` that is
not a declaration of the import.

[`Import/Env.lean`](../../PolyFun/IPFunctor/Scoped/Import/Env.lean) builds and reads the
environments of imported declarations. A declaration is a term in the context of its dependencies'
sorts, nearest first. `Scope.env` writes the environment of the dependencies' meanings as a chain
of `Env.cons` over `Env.empty`. `Scope.liftRel` writes the proof of `Env.LiftRel` between two such
environments from the dependencies' proofs. A frontend thus gives each declaration its meaning at
its dependencies' meanings, and assembles the proof of the fundamental lemma for the kernel to
check. `EnvReader` goes the other way: it reads the values of an explicit environment, the
position of a variable, and the entry that a lookup of a chain of `Env.cons` reaches.

[`Import/Apply.lean`](../../PolyFun/IPFunctor/Scoped/Import/Apply.lean) prints application
equations. From `N.meaning_eq : N.meaning = r`, `ApplyPrinter.applyEquation` writes
`∀ ns xs, apply (N.meaning ns) xs = r'`. It applies the outer abstractions of `r` to fresh
variables, evaluates the type level, and reads environment lookups off. `logApplyEquation` prints
the statement as a theorem to paste, with the proof `kernel_rfl`. When the right side wraps a
dependency's meaning, the proof first rewrites by `N.meaning_eq`, so that the kernel does not
unfold the dependency on both sides. The frontend supplies the type-level evaluator, the binder
telescope, the application former, the wrapper test and an inliner. The printer is not trusted:
the kernel checks the statement when it is pasted.

The [toy JSON frontend](../../PolyFunTest/IPFunctor/Scoped/Import/Toy.lean) imports the
[vectors tutorial](../../Examples/Tutorials/ScopedVectors.lean)'s language, inserting a coercion
after each size instantiation. Its [fixtures](../../PolyFunTest/IPFunctor/Scoped/Import/ToyImport.lean)
cover acceptance by both proofs, auxiliary and bundle declarations, a compiled auxiliary
definition that compiled code runs, equation lemmas, one of them on an auxiliary definition, a
theorem whose proof term only the kernel checks, a wrong proof of that theorem, a wrong scheme and a
mismatched source rejected in check mode, budgets that the kernel or the elaboration exhausts, a
bundle that fits only with per-declaration scopes, generated declarations that `#lint` skips
beside a hand-written one it reports, and decoding and elaboration errors at their paths. They
cover the registry: a repeated import that adds nothing, an import of the whole file after part of
it, and the refusals of another file, of other settings, of a hand-written declaration under the
prefix, and of a declaration named like a bundle declaration. Declarations with dependencies get
their meanings at the dependencies' meanings, and representation theorems assembled from the
dependencies' theorems, also for two dependencies of different schemes. `#toy_apply` prints
application equations, of a size-polymorphic declaration and of wrappers too, which `kernel_rfl`
proves once pasted. In commit mode, neither a rejection in the middle of a bundle, nor a wrong
proof of a theorem, nor a declaration that the kernel accepts and the code generator cannot compile
leaves a declaration or an axiom behind. The validation wrapper's axiom sweep includes both
modules.

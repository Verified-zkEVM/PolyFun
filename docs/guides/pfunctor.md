# Polynomial Functors and `FreeM`

Polynomial interfaces separate the shape of a request from its possible
responses. This guide connects that data to programs, morphisms, and trees;
the linked source gives the precise universe parameters and laws.

## Why polynomial functors

A **polynomial functor** is a pair `⟨A, B⟩` where

- `A : Type*` is the *position* / *shape* type;
- `B : A → Type*` is the *direction* / *arity* family.

Concretely, a `PFunctor` is a generic notion of "branching tree shape":
each shape `a : A` chooses a branching arity `B a`. This single primitive
captures inductive types (`W`-types), free monads on signatures, M-types
(coinductive types), event signatures for interaction trees, and the kind
of dependent typing needed for protocol move spaces.

The Niu–Spivak *Poly* category (positions and directions composed via
`Σ` / `Π`) is the categorical home of all of these. PolyFun internalizes
enough of that category to model:

- free monads on signatures (`PFunctor.FreeM`);
- displayed families and decorations over them
  (`PFunctor.FreeM.Displayed`);
- branch paths through trees (`PFunctor.FreeM.Path`);
- finite typed prefixes selecting residual subtrees (`PFunctor.FreeM.Cursor`);
- the cofree comonad / M-type (`PFunctor.CofreeC`);
- lenses and charts between polynomial functors as morphisms of two
  natural categories on `Poly`;
- numeric and structural ornaments (`PFunctor.Bound`).

References:
[`REFERENCES.md`](../../REFERENCES.md). Hancock-Setzer 2000,
Altenkirch-Ghani-Hancock-McBride-Morris 2015 (*Indexed Containers*),
Niu–Spivak 2025 (*Polynomial Functors: A Mathematical Theory of Interaction*),
McBride 2010 / Dagand-McBride 2014 (displayed algebras / ornaments).

## Containers and polynomial functors

A container and a polynomial interface specify the same data. The word
*position* changes meaning between the two conventions.

| Container terminology | Polynomial terminology | Lean and the program reading |
|---|---|---|
| Shape | Position | `a : P.A` is a request |
| Position or slot in shape `a` | Direction at position `a` | `b : P.B a` is a possible reply |
| Extension at `X` | Evaluation at `X` | `P.Obj X` pairs a request with a continuation `P.B a → X` |
| Container morphism | Lens | `toFunA` routes requests forward and `toFunB` maps replies back |
| Cartesian morphism | Cartesian lens | Each map on replies is bijective |
| One-hole context | Derivative | Select a slot and retain the labels at all other slots |

For example, a section `f : (a : P.A) → P.B a` fixes a reply at each request.
A run of a program under `f` follows one path, and
`FreeM.Path.ofHandler_eq_iff_agree_positions` says which other sections follow the same one:
those that agree with `f` at every request the run made. Their replies to other requests are free.
If two outputs differ, `FreeM.Path.exists_mem_positions_of_output_ne` finds a request on
the first run where the replies differ. This also holds when the replies determine which
requests come next.
See [the sections that select a path](../../PolyFun/PFunctor/Free/Path/Observation.lean).

The list of visited requests, in order and with repeats, concatenates under bind
(`FreeM.Path.positions_joinBind`) and maps forward along a lens
(`FreeM.Path.positions_pullMapLens`). Both laws hold for every completed path, whether or not a
section selects it. See [the path calculus](../../PolyFun/PFunctor/Free/Path/Charge.lean).

## Polynomial objects

Use Mathlib's `PFunctor.Obj.mk`, `.fst`, and `.snd` for values of `P.Obj α`.
Their simplification rules (`Obj.fst_mk`, `Obj.snd_mk`, and `PFunctor.map_eq`)
are the canonical constructor interface. Pattern matching and `cases` use
`Obj.rec`. Positions of an indexed sum `PFunctor.sigma F` have the same shape
of interface: build them with `sigma.mk i a`, project with `sigma.fst` and
`sigma.snd`, eliminate with `sigma.rec`, and rewrite their direction type with
`sigma.B_mk`. `sigma.mk i a` has type `(sigma F).A` at every transparency, so
statements about indexed-sum positions elaborate in ordinary-import consumers
and under `linter.tacticCheckInstances` without a local reducibility override
on `sigma`; prefer it to the anonymous constructor. Apply the projections as
`sigma.fst x` and `sigma.snd x`: field notation on a position resolves to
`Sigma.fst` and `Sigma.snd`, because the position type unfolds to a sigma type.
Other composite positions and directions that are genuine sigma types use the
ordinary sigma API.

A handler `Handler m P` is a structure with one field, `toFun : (a : P.A) → m (P.B a)`. It applies
like a function, `h a`, through a coercion that is the projection itself; a function does not
coerce to a handler, so a handler is built with `⟨f⟩` or `where toFun a := …`, and
`Handler.equivFun` is the equivalence with functions. Equalities of handlers use `ext`. A handler
built by the constructor is used through its application equation, which `@[simps]` generates, and
the linter `handlerApply` reports one that has none (see
[linting](../development/linting.md)).

Handlers combine along the same constructions: `Handler.sigma` answers an
indexed sum member by member, and `Handler.sum` (in
[`Handler/Sum.lean`](../../PolyFun/PFunctor/Handler/Sum.lean)) routes a binary
sum `P + Q` to one of two handlers; `f + g` is notation for it. `Handler.silent` answers the
silent interface `y` with the unit, `Handler.eraseSilent` drops the silent calls of a program over
`P + y`, and `Handler.liftM_sum_silent` relates the two
([`Handler/Silent.lean`](../../PolyFun/PFunctor/Handler/Silent.lean)). A handler is pulled back
along a lens by
`Handler.comapLens`: a request is answered at its translation, and the answer is
translated back. `Handler.liftM_mapLens` says that interpreting a program
relabelled along a lens is interpreting the original program through the
pulled-back handler, and `FreeM.liftMHom_comp_mapLensHom` bundles it with the
monad morphism `FreeM.mapLensHom`. A sum handler pulled back along `Lens.inl` is
its left component (`sum_comapLens_inl`), so interpreting a program relabelled
into the sum along `Lens.inl` uses only the left handler
(`liftM_sum_mapLens_inl`, which needs only `Monad`). Lenses between monomials,
the shape of input/output transformers and of proof-system context lenses, are
built with `Lens.ofMonomial`, `monomialMapFst`, and `monomialMapSnd` in
[`Lens/Monomial.lean`](../../PolyFun/PFunctor/Lens/Monomial.lean).

The lens maps for sums, products, tensors and composition products, and for indexed sums
and products, compose componentwise. To rewrite two successive maps, use
`Lens.sumMap_comp_sumMap`, `Lens.prodMap_comp_prodMap`, `Lens.tensorMap_comp_tensorMap`,
`Lens.compMap_comp_compMap`, `Lens.sigmaMap_comp_sigmaMap` and `Lens.piMap_comp_piMap`.
`Lens.tensorMap_comp` and `Lens.compMap_comp` state the two monoidal laws in the other
direction. Charts have the sum, product, tensor and indexed laws under the same names.

A lens can also carry weights backward. For each output direction with nonzero weight,
`Lens.bangWMap` adds that weight to the input direction selected by the lens. The input and
output direction types can be infinite because each weighting has finite support. For weights
in an additive commutative monoid, `Lens.liftAddHom_bangWMap` identifies the sum obtained by
evaluating additive labels on those input weights with the sum obtained by transporting the
labels forward with `Lens.mapObj` and evaluating them on the output weights.
[Weighted directions](../../PolyFun/PFunctor/Lens/BangW.lean)

For real-valued entries at a fixed shape, `Lens.euclideanGather` reads the coordinate selected by
each output. It is continuous and linear, so its Fréchet derivative at every input is the
same gather. When the input and output direction types are finite, `Lens.euclideanGather_adjoint`
identifies the Hilbert adjoint of gathering with `Lens.bangWMap` on output weights.
`Lens.fderiv_euclideanGather_adjoint` gives the same identity at a differentiation point.
Import the [Euclidean lens module](../../PolyFun/PFunctor/Lens/BangW/Euclidean.lean)
for these statements. The [tree example](../../Examples/Tutorials/TreeTensorEuclidean.lean) applies
the result to a vector traversal and reads the adjoint from the prepared reverse buffer.

## Representables, Yoneda, and natural transformations

`Lens.fromPurePowerEquiv : Lens (y^S) Q ≃ Q.Obj S` is the Yoneda lemma for polynomials, and
`Lens.equivPiObj : Lens P Q ≃ ((a : P.A) → Q.Obj (P.B a))` reads a lens as its value on each
generic element `Obj.mk a id`. Lenses are exactly the natural transformations between
actions: the action `Lens.mapObj` is natural (`Lens.mapObj_map`), and every natural family
`η X : P.Obj X → Q.Obj X`, with components at the source's direction universe, is the action
of exactly one lens (`Lens.existsUnique_mapObj`), namely `Lens.ofNatural η`
(`Lens.mapObj_ofNatural`). `Lens` stays the carrier; convert a natural family once with
`Lens.ofNatural`. `Obj.punitEquiv` and `Obj.pemptyEquiv` compute `p(1) ≃ P.A` and
`p(0)`, and `Lens.purePowerMap` is the representable map `y^S ⇆ y^R` of a function `R → S`.

[`Equiv/Special.lean`](../../PolyFun/PFunctor/Equiv/Special.lean) presents every polynomial as
the sum of the representables at its directions (`Equiv.sigmaPurePower`) and defines the
pure-power (the book's representable), constant, linear, and monomial classes up to `≃ₚ`. `isPurePower_iff`,
`isConstant_iff`, `isLinear_iff`, and `isMonomial_iff` characterize them by positions and
directions. Lean infers `IsPurePower (y^A)` for every exponent `A`. For any
`h : IsPurePower P`, `h.exists_equiv` gives the existence of an exponent and a polynomial
equivalence.

[`Lens/Universal.lean`](../../PolyFun/PFunctor/Lens/Universal.lean) states the universal
properties of sums and products as hom-set equivalences (`Lens.sigmaEquiv`, `Lens.piEquiv` with
the projections `Lens.piProj`, and the binary `Lens.sumEquiv` and `Lens.prodEquiv`), and shows
that the actions of sums and products are sums and products of actions (`Obj.sigmaEquiv`,
`Obj.piEquiv`, `Obj.sumEquiv`, `Obj.prodEquiv`). It also reduces lenses into and out of the
special polynomials to functions: `Lens.fromLinearEquiv` and `Lens.fromConstEquiv` (with
`Lens.toConstEquiv`, the adjoint quadruple between `Set` and `Poly`), `Lens.sectionEquiv` for
sections `Lens p y`, `Lens.toPurePowerEquiv` and `Lens.toMonomialEquiv` for lenses into
representables and monomials, and `Lens.sectionTensorEquiv` for sections of `p ⊗ q`.

## Monoidal structures

[`Lens/Coherence.lean`](../../PolyFun/PFunctor/Lens/Coherence.lean) states the coherence laws of
the parallel product `⊗` (pentagon, triangle, braiding naturality, symmetry, both hexagons) and of
the composition product `◃` (associator and unitor naturality, pentagon, triangle) at independent
universes. All of them hold by `rfl`. The same file proves that `◃` acts as the composite of
actions, `Obj.compEquiv : (P ◃ Q).Obj X ≃ P.Obj (Q.Obj X)`, with `◃ₗ` as the horizontal composite,
and splits composition powers with `Lens.Equiv.compNthAdd`.

[`Category/Monoidal.lean`](../../PolyFun/PFunctor/Category/Monoidal.lean) packages these as Mathlib
structures. Each structure has its own carrier, because a monoidal instance is keyed on its
carrier:

* `LensCat` is a `CartesianMonoidalCategory` for `*` and `1`;
* `TensorCat` is a `SymmetricCategory` for `⊗` and `y`;
* `CompCat.{u, v}` (polynomials at `{max u v, v}`) is a `MonoidalCategory` for `◃` and `y`.

Their coherence fields are the `rfl` lemmas above, and Mathlib's `monoidal` tactic closes
coherence goals in them. Each carrier is a one-field structure over `PFunctor`, built with `of`
and read back with `toPFunctor`, so Mathlib's monoidal `⊗` on carrier objects and PolyFun's
polynomial `⊗` stay distinct with `open scoped PFunctor`. `LensCat.Iso.mk`, `TensorCat.Iso.mk`
and `CompCat.Iso.mk` turn lens equivalences into isomorphisms; `Iso.toLensEquiv` inverts each of
them definitionally, and `lensEquivEquivIso` packages the pair. Morphisms of each carrier have an
`ext` lemma (`hom_ext`).

[`Category/Factorization.lean`](../../PolyFun/PFunctor/Category/Factorization.lean) restates the
vertical–cartesian factorization system of
[`Lens/Factorization.lean`](../../PolyFun/PFunctor/Lens/Factorization.lean) with Mathlib's
`MorphismProperty`: `LensCat.vertical` and `LensCat.cartesian` are multiplicative, every lens
factors through them (`HasFactorization`), a `Lens.DiagonalFiller` is a `CommSq.LiftStruct`, and
the isomorphisms of `LensCat` are the lenses in both classes.

For a given lens, Lean can infer `Lens.IsCartesian` and `Lens.IsVertical` through composition
and polynomial operations. This example uses `PolyFun.PFunctor.Lens.Factorization`.

```lean
open PFunctor

example {P Q : PFunctor} (l : Lens P Q) [l.IsCartesian] :
    ((Lens.id Q ∘ₗ l) ⊎ₗ l).IsCartesian := inferInstance
```

For a cartesian witness `h`, use `h.bijective a` for the bijection on directions at position
`a`. A vertical witness provides `h.bijective` on positions. The explicit closure lemmas such
as `h₁.comp h₂` also accept proofs directly.

[`Category/MonoEpi.lean`](../../PolyFun/PFunctor/Category/MonoEpi.lean) characterizes the
monomorphisms and epimorphisms of `LensCat`. A lens is a monomorphism exactly when it is
injective on positions and surjective on every direction map (`LensCat.mono_iff`). It is an
epimorphism exactly when it is surjective on positions and every *joint* fibre map
`Lens.fiberJoint` is injective (`LensCat.epi_iff`). The joint fibre map sends a target direction
to its images at all source positions over it, so an epimorphism can have no injective direction
map at all. The sufficient halves, `Lens.cancel_left` and `Lens.cancel_right`
([`Lens/MonoEpi.lean`](../../PolyFun/PFunctor/Lens/MonoEpi.lean)), hold across universes.
`LensCat` is `Balanced`. A cartesian lens is a family of direction equivalences
(`Lens.cartesianEquiv`, with the computable inverse `Lens.ofDirectionEquiv`). Into a sum, it routes
each position to one summand (`Lens.cartesianSumEquiv`), and it is a monomorphism exactly when it
is injective on positions.

Every Mathlib structure here lives in one category, so it fixes one universe pair:
`LensCat.{uA, uB}`, `TensorCat.{uA, uB}`, `CompCat.{u, v}`. The lens-level statements they repackage, such as
the coherence laws, `Lens.nonempty_diagonalFiller` and lens equivalences `≃ₗ`, relate polynomials
in independent universes and remain the general form. Use the Mathlib structures to reach
Mathlib's theorems and tactics, and the lens-level statements otherwise.

`≃ₗ`, `≃c` and `≃ₚ` are groupoids in the Mathlib style: `refl`, `symm` and `trans` carry
`simps` projections and the `refl`/`symm`/`trans` attributes, `Trans` instances chain them in
`calc` across universes, and `symm_symm`, `trans_refl`, `symm_trans_self` and `toLens_injective`
(`toChart_injective`) hold. Lenses out of `0` and into `1` are `Unique`.

## Where to start

| Task | Modules |
|---|---|
| Describe an interface and translate requests/replies | [Basic](../../PolyFun/PFunctor/Basic.lean), [lenses](../../PolyFun/PFunctor/Lens/Basic.lean), [charts](../../PolyFun/PFunctor/Chart/Basic.lean), [Yoneda](../../PolyFun/PFunctor/Lens/Yoneda.lean) |
| Write and interpret a well-founded program | [FreeM](../../PolyFun/PFunctor/Free/Basic.lean), [handlers](../../PolyFun/PFunctor/Handler.lean), [first tutorial](../tutorials/first-program.md) |
| Inspect or decorate a program | [Paths](../../PolyFun/PFunctor/Free/Path.lean), [cursors](../../PolyFun/PFunctor/Free/Cursor.lean), [stopping rules](../../PolyFun/PFunctor/Free/Cursor/Stopping.lean), [one-hole contexts](../../PolyFun/PFunctor/Free/Context.lean), [displayed programs](../../PolyFun/PFunctor/Free/Displayed.lean) |
| Model stateful behavior | [Dynamical systems](../../PolyFun/PFunctor/Dynamical/Basic.lean), [resumable execution](execution.md#resumable-execution), [computation model guide](computation-models.md) |
| Compare possibly infinite trees | [M-types](../../PolyFun/PFunctor/M.lean), [resumptions](../../PolyFun/PFunctor/Resumption.lean) |
| Study the categorical structure | [Monoidal structures](../../PolyFun/PFunctor/Category/Monoidal.lean), [coherence](../../PolyFun/PFunctor/Lens/Coherence.lean), [Tensor internal hom](../../PolyFun/PFunctor/InternalHom.lean), [cartesian exponential](../../PolyFun/PFunctor/CartesianClosed.lean), [mathematical background](../reference/mathematical-background.md) |
| Relate free and cofree constructions | [Pattern runs on matter](../reference/pattern-runs-on-matter.md) |
| Present an inductive program type as a free monad | [signature derivation](../../PolyFun/PFunctor/Free/DeriveSig.lean), [codes and relational lifts](../../PolyFun/PFunctor/Free/Code.lean), [relations between codes](../../PolyFun/PFunctor/Free/CodeRel.lean), [cost over codes](../../PolyFun/PFunctor/Free/WP/Cost.lean), [free monads modulo equations](../../PolyFun/PFunctor/Free/Quotient.lean) |
| Take one value out of a layer, or differentiate an interface | [derivatives and one-hole contexts](../../PolyFun/PFunctor/Derivative.lean), [marks on directions](../../PolyFun/PFunctor/Display/Marks.lean), [selected trees](../../PolyFun/PFunctor/Display/Selected.lean) |
| Work with Σ, Π and pullback along maps | [slices and the distributive law](../../PolyFun/PFunctor/Slice.lean), [natural models](../../PolyFun/PFunctor/NaturalModel.lean) |

### Signatures of program types

`derive_free_sig T` reads an inductive type `T p₁ ⋯ pₘ α` of program trees (one return
constructor `ret (a : α)` and operations with at most one continuation) and defines its
operations `T.Op`, the polynomial functor `T.Sig`, the equivalence
`T.equivFreeM : T p₁ ⋯ pₘ α ≃ PFunctor.FreeM (T.Sig p₁ ⋯ pₘ) α` with its two round trips, the
one-operation summands `T.Sig.op` and the decomposition `T.sigEquivSum` of `T.Sig` as their sum.
The option `(bind := f)` adds `T.toFreeM_bind`; the option `(code := true)` adds the code
`T.code` of the signature (`PFunctor.Code`, a list of telescopes of fields ending in a
direction type) and `T.equivCode`, so that the relational lift `PFunctor.FreeRel`
(`Code.Rel`), the heterogeneous lift `PFunctor.HFreeRel` along a relation between codes of the
same shape, and the cost fold `PFunctor.FreeM.cost` of a charge apply to `T`.

`PFunctor.QFreeM T` is the free monad modulo an equational theory `T`, a lawful monad and the
free model of `T`; for a quotient container (a polynomial functor with a group of symmetries of
the directions at each position) it is the initial algebra of `X ↦ α ⊕ ⟦Q⟧ X`.

`PFunctor.Slice` gives the adjoint triple `Σ_f ⊣ f* ⊣ Π_f` on families, the polynomial functor
`P_f` of a map, the distributive law of `Π` over `Σ`, and the closure of `IPFunctor` under Σ, Π
and pullback. `PFunctor.NaturalModel` gives the Σ- and Π-structures of a universe polynomial as
cartesian maps of polynomials, and Awodey's Π-pullback square.

Mathlib owns `PFunctor`, its object action, and W/M-type foundations. CSLib
owns the basic polynomial constructions (`A y^ B`, `C`, `linear`,
`selfMonomial`, `y^ B`, `y`, `0`, `1`, `P + Q` and `P * Q`), `PFunctor.FreeM`,
its fold `FreeM.foldFreeM`, and the equivalence `FreeM.equivWOfIsEmpty`
between a free monad with an empty leaf type and the W-type. PolyFun extends
those definitions instead of introducing parallel foundational types. The [repository map](../reference/repo-map.md)
explains the staging library `ToCslib`.

## CSLib's polynomial constructions

`PolyFun.PFunctor.Basic` re-exports `Cslib.Foundations.Data.PFunctor.Basic`,
and the constructions it supplies keep CSLib's transparency:

- `monomial`, `C`, `linear`, `selfMonomial`, `purePower` and `y` are reducible
  abbreviations of one structure literal, so `(A y^ B).B a` is `B` during
  elaboration, unification and instance search. `Unique y.A`,
  `Unique (y.B a)`, `Unique ((linear α).B a)`, `Unique (y^ β).A` and
  `IsEmpty ((C α).B a)` are found by unfolding, without dedicated instances.
  Simp's projection step computes `(C A).A`, `(y^ B).B a` and the other heads
  and children, so PolyFun's equations `C_A`, `C_B`, `y_A`, `y_B`,
  `linear_A`, `linear_B`, `selfMonomial_A`, `selfMonomial_B`, `purePower_A`
  and `purePower_B` are plain lemmas for `rw` and `simp only`.
- `P + Q` elaborates through CSLib's `instHAddPFunctor` to `PFunctor.add`, and
  `P * Q` through `instHMulPFunctor` to `PFunctor.prod`; both definitions are
  `implicit_reducible`. Instance search therefore does not see through `P + Q`:
  a `Unique ((P + Q).B (.inl a))` goal needs an explicit instance or a rewrite,
  such as PolyFun's `add_B_inl` and `add_B_inr`. When `P + Q` does not
  elaborate at the intended universes, write the named spelling
  `PFunctor.add P Q`.
  The homogeneous `Add PFunctor` and `Mul PFunctor` instances were deliberately
  removed: use CSLib's single `HAdd`/`HMul` route, or the named `add`/`prod` operations.
- CSLib's global simp lemmas include `hAdd_A` and `hAdd_B` (which rewrites
  `(P + Q).B t` to `Sum.rec P.B Q.B t` for every `t`, not only constructors),
  `hMul_A`, `hMul_B`, `zero_A`, `zero_B`, `one_A`, `one_B`, `C_pempty`,
  `C_punit`, `linear_punit`, `selfMonomial_punit`, `purePower_punit`,
  `add_eq_add` and `prod_eq_mul`.
- The universe parameters of `purePower` are
  `.{uB, uA}`, child universe first; those of `prod` and `instHMulPFunctor`
  are `.{uA₁, uA₂, uB₁, uB₂}`; `instZeroPFunctor` and `instOnePFunctor` take
  the child universe first. `Section` (`PolyFun.PFunctor.Lens.Basic`) uses the
  interface's universe pair for both endpoints.

Three rules follow from this transparency:

- Do not declare instances on the positions or directions of an abbreviated
  polynomial, such as `y.A` or `(linear α).B a`. Their keys reduce to `PUnit`
  or `PEmpty`, so they apply to every `Unique PUnit` or `IsEmpty PEmpty` goal
  and can leave universe metavariables behind; instance search already finds
  the `PUnit` and `PEmpty` instances by unfolding.
  The positions of `0` and `1` do not unfold, because the `Zero` and `One`
  projections are not reducible. CSLib declares their instances,
  `instIsEmptyZeroPFunctor` and `instUniqueOneA`, at child universe `0`, which
  leaves no universe undetermined. Do not declare them again with the child
  universe free: the later instance takes priority, and search then fails at
  every pair of universes.
- Write implicit type arguments on simp left-hand sides in their reduced form,
  for example `(Sum.inl op : F.A ⊕ PUnit)` rather than an ascription through
  `(F + y).A`. Simp reduces `P.B a` to the concrete direction type before it
  consults its index when `P` is one of these abbreviations, so a lemma about
  a generic `P` whose left side carries `P.B a` in an implicit argument, as
  `FreeM.lift a` does, needs `no_index` on that argument, as in
  `Handler.Stateful.run_lift`, `FreeM.support_lift` and CSLib's
  `FreeM.foldFreeM_lift`. A `>>=` on such a left side is written
  `Bind.bind (α := no_index (P.B a))`, as in
  `FreeM.isRollBound_lift_bind_iff'`, and
  [`ConcreteSimp.lean`](../../PolyFunTest/PFunctor/ConcreteSimp.lean) tests
  each lift equation on a concrete interface. `no_index` does not help when an
  explicit argument whose type mentions `P.B a` precedes the lift, as the
  predicate of `FreeM.allOutputs_lift` does, because simp unifies that argument
  before `P` is known; the
  [upstream page](../development/upstream.md#remaining-abstraction-boundaries)
  lists the lemmas that still miss.
- Do not put `OfNat.ofNat`, `One.one` or `Zero.zero` in a simp set. `1` is
  literally `PUnit y^ PEmpty`, which `C_punit` folds back to `1`, so simp
  loops; use `inferInstanceAs` for the instance or a projection lemma such as
  `one_B` for the equation.

## Mental model

- `PFunctor` is a *small* gadget: just `(A : Type, B : A → Type)`. Almost
  every interesting structure in PolyFun is built by combining a few of
  these via `+` / `*` / `⊗` / `Σ` / `Π` / composition, or by taking the
  free monad / cofree comonad / lens / chart of one.
- `FreeM P` is the free monad on `P` (the upstream cslib type). Operationally
  it is the inductive type of well-founded `P`-branching trees with `α`-leaves,
  built from a `pure` leaf and a combined `liftBind` step. It is the syntax of
  "programs" in the signature `P`.
- `CofreeC P` is the cofree comonad on `P`. Coinductively, it is the
  type of possibly infinite, fully-decorated `P`-trees. `CofreeP P` packages the
  same data polynomially: an unlabelled M-tree is a position and each finite
  rooted vertex is a direction; `(CofreeP P).Obj X ≃ CofreeC P X` labels all
  such vertices by `X`. Its root/vertex-concatenation lenses form the cofree
  substitution comonoid, while `CofreeP.map` supplies the heterogeneous
  lens-level functorial action. `Comonoid.Hom` requires its two carrier
  universe pairs to agree. The current `CofreeP.mapHom` API ensures that by
  choosing a common generator universe pair, so both resulting comonoid
  universes are definitionally `max uA uB`. This API requires the shared
  maximum explicitly. `CofreeP.homEquiv` packages the cofree
  universal property at the same fixed-maximum boundary, while its underlying
  coiteration remains fully heterogeneous. `CofreeP.laxTensor` synchronizes
  two behavior trees node by node and proves the concrete naturality and
  monoidal coherence equations without installing an abstract monoidal-functor
  instance. PolyFun separately formalizes
  `LawfulMonad (FreeM P)` and `LawfulComonad (CofreeC F)`; those type-level
  structures are not the paper's polynomial module action. The latter is
  `FreeP.runOn p q : Lens (FreeP p ⊗ CofreeP q) (FreeP (p ⊗ q))`: it executes a
  finite pattern against potentially infinite matter, is natural in both
  inputs, agrees with the paper's convolution/free-universal construction
  `FreeP.xi`, and satisfies the concrete unit and associativity equations.
- `Lens P Q` and `Chart P Q` are the two natural categorical morphisms
  between polynomial functors. Lenses go `forward on positions, backward
  on directions`; charts go forward on both. Both categories are useful
  and distinct.
- `Displayed D s` is the dependent-types view of "decorating every node
  of a tree with extra data". `Decoration Γ s` is the special case where
  the data only depends on the local position.

## What lives where downstream

- `PolyFun/ITree/` (see [`itree.md`](itree.md)) builds interaction trees
  as the M-type of a one-step polynomial functor. It uses
  `PolyFun/PFunctor/M.lean` and the cofree apparatus.
- `PolyFun/Interaction/Basic/` (see [`interaction.md`](interaction.md))
  builds protocol `TypeTree`s as `PFunctor.FreeM TypeTree.basePFunctor PUnit`,
  i.e. `PUnit`-leaved free trees on a particular base polynomial. Most
  of the interaction framework is just a dependent-typed dressing on top
  of `FreeM` plus `Decoration` / `Displayed`.

If a concept appears redundant between layers, the substrate version
(here, in `PFunctor/`) is almost always the load-bearing one. Downstream
layers exist to give protocol-flavored names and ergonomics; the maths
lives in `PFunctor/Free/`, `PFunctor/Cofree.lean`, and `PFunctor/Cofree/`.

The execution API exposes `TraceList.positions` and `FreeM.Path.positions` for ordered input
observations, including repeated inputs. Prefer these over mapping a bare `Sigma.fst` across
the event carrier, and build or destructure paths through `Path.cons` / `Path.head` /
`Path.tail` rather than the anonymous constructor and projections of the underlying sigma.

For a log stored as a list, pass `FreeMonoid.ofList log` to the trace operations.
`TraceList.occurrences_eq_length_filter` gives the length after filtering by position.
`TraceList.getAt?_eq_some_iff` identifies a successful lookup with the corresponding
entry of that filtered list. Use these equations explicitly when crossing to a list.
For reasoning within traces, the multiplication and generator laws keep the trace intact.

## Object equality

Use Mathlib's `PFunctor.Obj.mk`, `Obj.fst`, `Obj.snd`, and `Obj.rec` when
constructing or eliminating the object action. `PFunctor/Obj.lean` supplies
`Obj.ext`, its generated `Obj.ext_iff`, and `Obj.mk.inj` / `Obj.mk.inj_iff` for
dependent equality. These use shape equality and heterogeneous equality of
child functions, without normalizing public statements to `Sigma`.
Positions and directions which are themselves Sigma types still use the
ordinary Sigma API. The indexed counterpart in `IPFunctor/Basic.lean` preserves
the source fiber of each child.

## Derivatives and one-hole contexts

`PFunctor.derivative P` is the polynomial functor of one-hole contexts of `P`. A position is a
position of `P` with one of its directions, the hole, and its directions are the other
directions. An element of `(derivative P).Obj α` is a layer of `P` with the value at the hole
missing.

`Obj.unplug x b` takes the value at direction `b` out of the layer `x`, and returns the context
and the value. It takes no hypothesis. `Obj.plug d v` puts `v` at the hole of the context `d`.
It compares each direction with the hole, so it takes `[∀ a, DecidableEq (P.B a)]`. The two are
inverse (`Obj.plug_unplug`, `Obj.unplug_plug`, `Obj.unplugEquiv`).

`Lens.derivativePlug P` is the lens from `derivative P * y` to `P` of Niu–Spivak Example 3.22.
It forgets the hole on positions, and it is cartesian. Its action on objects is `Obj.plug`
(`Lens.mapObj_derivativePlug`).

The rules of calculus are equivalences `≃ₚ` in `PFunctor.Equiv`: `derivativeSumEquiv`,
`derivativeProdEquiv`, `derivativeCEquiv`, `derivativeYEquiv`, `derivativeMonomialFinEquiv` and
`derivativeCompEquiv`. `derivativeCongr` takes the derivative of an equivalence. Only the chain
rule takes decidable equality of directions, and only of the outer polynomial functor. Its forward maps form the lens `Lens.derivativeComp`, which is an
isomorphism with no hypothesis (`Lens.derivativeComp_toFunA_bijective` and its `IsCartesian`
instance).

`derivative` has no reducibility attribute. A position of `derivative P` is built with the
anonymous constructor `⟨a, b⟩` and read with the sigma projections, and a direction is a
subtype element. Instance search does not unfold `(derivative P).B i`, so
`instDecidableEqDerivativeB` supplies decidable equality of directions, which a value needs to
go back into a context of `derivative (derivative P)`.

`rfl` and `decide` evaluate `derivative`, `Obj.unplug`, `Obj.plug`, the plug lens and the rules
on closed terms. `Obj.unplugEquiv` is evaluated by `Obj.unplugEquiv_apply` and
`Obj.unplugEquiv_symm_apply`.

The plug lens is universal (`PolyFun/PFunctor/Derivative/Universal.lean`). A cartesian lens
`l : Q * y ⇆ P` sends one direction of `P` at each position to the direction of `y`, and that
direction is a hole: `Lens.factorOf l hl : Q ⇆ derivative P` is cartesian, and
`Lens.plugOf P g` applies `g` and then plugs. The two are inverse
(`Lens.cartesianDerivativeEquiv`), so the derivative is the interface with one hole up to a unique
cartesian lens.

A finite interface is counted by the polynomial `∑ a, X ^ |P.B a|` in `ℕ[X]`
(`PFunctor.count`, in `PolyFun/PFunctor/Derivative/Count.lean`). Counting turns marks into
Mathlib's operations on polynomials: the derivative is counted by `Polynomial.derivative`
(`count_derivative`), `k` ordered marks by the `k`-th iterated derivative
(`count_unmarked_embeddingsOfCard`), and a set of `k` marks by the Hasse derivative
`Polynomial.hasseDeriv k` (`count_unmarked_subsetsOfCard`). When the directions have sorts in
`σ`, `partialDerivative P sort i` marks one direction of sort `i`, the derivative is the sum of
the partial derivatives (`derivativeEquivSigma`), and the count in `MvPolynomial σ ℕ`
(`mvCount`) turns the partial derivative into `MvPolynomial.pderiv i` (`pderiv_mvCount`). For a
sum of two interfaces sorted by summand, the partial derivative in the first summand is the
derivative of the first interface (`partialDerivativeSumInlEquiv`): a hole at a request of one
of them.

Use `mvCountWith P sort w` to keep the joint counts when request `a` has weight `w a`.
Setting all variables to the same indeterminate recovers `countWith` by
`mvCountWith_diagonal`. For distinct sorts, `eval_pderiv_pderiv_mvCountWith` counts
pairs with one answer of each sort, with each pair carrying its request's weight.
For probability weights this is the expectation of the product of the counts,
even when the counts are dependent.

### Contexts of free programs

`PolyFun/PFunctor/Free/Context.lean` applies the derivative to free programs. A
`FreeM.Frame P α` is an element of `(derivative P).Obj (FreeM P α)`: a request, the answer
taken, and the programs at the other answers. A `FreeM.Context P α` is a list of frames, from
the root to the hole. `FreeM.Context.plug ctx r` puts the program `r` at the hole. Contexts
compose by list append (`Context.plug_append`), and `bind` and `map` act on a context frame by
frame (`Context.bind_plug`, `Context.map_plug`).

A cursor is a context that plugs back. `Cursor.Spine.toContext` reads the context of a cursor
and takes no hypothesis. `Context.toSpine ctx r` is the cursor into `Context.plug ctx r` with
residual `r`. By `Cursor.Spine.equivContext`, the cursors into `program` with residual `r` are
the contexts that plug `r` to `program`. By `Context.sigmaCursorEquiv`, a program with a cursor
is a context together with a program. Plugging compares each answer with the answer taken, so
`Context.plug` and what depends on it take `[∀ a, DecidableEq (P.B a)]`.

`rfl` and `decide` evaluate `Context.plug` and `Cursor.Spine.toContext` on closed programs. The
two equivalences, `Context.toSpine` and `Cursor.Spine.cast` are used through their equations:
the `apply` lemmas, `Context.toContext_toSpine` and `Cursor.Spine.cast_rfl`.

`Cursor.plug` extends a path of the residual to a path of the program. A path
visits a cursor exactly when its event log begins with the cursor's trace
(`Cursor.exists_plug_iff`). In a fixed program that trace determines the cursor
(`Cursor.trace_injective`). Use `Path.exists_forked_of_trace_prefix` to recover
a shared cursor and two continuations from a common log prefix. A prefix can
end at a leaf. When another event follows, `Cursor.head?_eq_of_trace_plug`
identifies the request without assuming that the answers differ.

A context reads as a function on values. `Context.wpFold Φ ctx post` is the value at the root as
a function of the value at the hole, for the fold of a specification `Φ`, and the fold of a
plugged program is that function at the fold of the program at the hole (`wpFold_plug`,
`Cursor.Spine.wpFold_toContext`). `Context.withHole ctx` is the context as a program that
returns `none` at the hole, and plugging is sequencing after it
(`Context.plug_eq_withHole_bind`). Under answer measures the reading is affine in the value at
the hole, and its slope is the mass of the answers taken. See the
[program logic guide](program-logic.md) and the [probability guide](probability.md).

### Contexts of possibly infinite trees

`PolyFun/PFunctor/M/Context.lean` applies the derivative to `M P`. An `M.Context P` is a list of
elements of `(derivative P).Obj (M P)`, from the root to the hole, and `M.Context.plug` puts a tree
at the hole. A vertex of a tree is such a context: `M.Vertex.toContext` reads it, plugging the
subtree at the vertex gives the tree back (`M.Vertex.plug_toContext`), and the context determines
the vertex (`M.Vertex.toContext_injective`). Depth, concatenation and the split at a depth are
`length`, append, `take` and `drop` of the context. A prefix of an orbit of a system is a context
of its behaviour tree (`DynSystem.Prefix.toContext`, `DynSystem.Prefix.plug_toContext`, in
`PolyFun/PFunctor/Dynamical/Context.lean`), so the prefixes of a concurrent execution are too.

### Marks on directions

A display `S` over `P` marks directions. A displayed position `c : S.position a` is a
configuration of marks at `a`, and `S.direction a c b` is the type of the marks on the direction
`b`. `Display.total S` is the polynomial of the marks. `Display.unmarked S` is the polynomial of
the directions without a mark, over the same positions. It takes no decidability hypothesis.

The derivative is the case of one mark: `Display.unmarkedSingleEquiv` is an equivalence from
`unmarked (single P)` to `derivative P` that is the identity on positions. A layer with one mark
is the value at the mark together with a one-hole context (`Display.markedObjSingleEquiv`, on
`Display.MarkedObj`). `Display.andThen S T` marks with `S` and then marks the unmarked
directions with `T`, and its unmarked half is that of `T` (`Display.unmarkedAndThenEquiv`). Two
ordered marks therefore leave the second derivative (`Display.unmarkedTwoOrderedEquiv`).

`Display.ofMarks config marked` is the display of a predicate on directions for each
configuration, and `Display.ofPredicates` is an instance (`Display.ofPredicates_eq_ofMarks`).
The named displays are `single`, `atMostOne`, `all`, `subsetsOfCard k`, `embeddingsOfCard k`
(`k a` marks in order on different directions) and `sample`. In
`sample P` a configuration is a finite list of directions and each index is a mark, so a
direction that occurs twice carries two marks. `Display.ContainsMarked S a G` says that the set
`G` of directions at `a` contains every marked direction of some configuration. For `single` it
says that `G` is nonempty, for `all` that `G` is everything, and for `subsetsOfCard k` that `G`
has a subset of `k a` directions.

### Selected trees

Evaluating a display `S` down a program `t` gives a family of runs of `t`: a configuration at
each node that is reached, and a subtree below each mark. This is the selected tree
`Display.Selected S F t`, with a value of `F x` at each leaf that returns `x`. It is an
abbreviation of `FreeM.Displayed (S.toDisplayedAlgebra F) t`. Each leaf follows a path of the
program (`Selected.Leaf.path`) and holds a value over the output of that path
(`Selected.Leaf.value`).

The forms of position in a program are selected trees. One mark at every node is a path
(`Selected.pathEquiv`), at most one mark is a cursor (`Selected.cursorEquiv`), and every
direction marked is a value for every path (`Selected.allEquiv`). Other displays give trees of
runs: `subsetsOfCard k` branches over `k a` answers at each call of `a`.

Two programs in sequence put the selected trees of the second at the leaves of the first.
`Selected.bindEquiv` states this for `t.bind g`, and its inverse is `Display.bind`. A leaf of
the result is a leaf over `t` together with a leaf of the tree it holds (`Selected.Leaf.bindEquiv`).
`Selected.appendEquiv` states the same for `FreeM.append s₁ s₂`, whose second program reads the
path of the first: the family over the paths of `s₁` is a family over the outputs of
`FreeM.withPath s₁`. The game reading of a display, which says when a selected tree with
accepting leaves exists, is in the [program logic guide](program-logic.md). The bound on the
probability of a postcondition by the probability that a finder returns such a tree is in the
[probability guide](probability.md).

## Comonadic structure and pairing

`Comonad` supplies `Functor`, `Extract`, and `Extend`. `LawfulComonad` adds the
usual counit, associativity, and map-compatibility laws. `Coapplicative` is an
independent choice of context pairing, with its own law class; generic comonad
consumers do not obtain a pairing instance automatically. `EnvT` and `StoreT`
lift these interfaces separately. Concrete pairings retain their meaning:
streams zip pointwise, while `CofreeC` retains the left tree and the right root
value. A consumer using only pairing can ask for `Coapplicative` or the smaller
operation class it needs. A consumer already requiring `Comonad` should add
`Coseq` for pairing, rather than another independent `Coapplicative` assumption:
the latter also chooses `Functor` and `Extract` data and can create conflicting
instances. Concrete instances share those operations, but two arbitrary class
parameters do not assert that they agree.

The [Parliament walkthrough](../../Examples/Parliament/Docs/walkthrough.md) applies these
APIs to legal meeting inputs, finite prefixes with event labels, safety specifications,
and the application's resumption semantics. Its writer-handler erasure proof instantiates
`runChunk_natural` without changing the underlying application machine.

## Generating polynomials of finite runs

`PFunctor.count` gives every request weight one. `PFunctor.countWith` takes a weight in a semiring
for each request. The coefficient of degree `n` is then the total weight of the requests with `n`
answers (`coeff_countWith`), and marking a set of `k` answers is still counted by the `k`-th Hasse
derivative (`countWith_unmarked_subsetsOfCard`). `PFunctor.ofArity size` is the interface with
`size i` answers to request `i`. Its weighted count is the generating polynomial of the statistic
`size`.

For a tuple of choices, add the sizes of the coordinates and multiply their weights.
`PFunctor.countWith_ofArity_pi` gives the product of the coordinate polynomials over any
commutative semiring. The choices may have different types. For example, two Boolean choices
with weights 2 at size zero and 3 at size one give `(2 + 3X)²`. The coefficient 12 at size
one comes from the two choices of which coordinate contributes one. In a probability model,
the product formula requires the joint mass to factor.

[`FreeM.pathPolynomial`](../../PolyFun/PFunctor/Free/Measure/Moments.lean) applies this to the
completed paths of a program. It takes a cost in `ℕ` for each path and a reward for each result. A
path contributes one monomial. Its exponent is the cost of the path, and its coefficient is the
probability of the path times the reward of its result. With unit reward the coefficient of degree
`j` is the probability of paying exactly `j` (`coeff_pathPolynomial_one`).

The Hasse derivative of order `k` at one is the expected number of ways to choose `k` paid units
(`hasseDeriv_pathPolynomial_eval_one`). At order one this is the expected charge
(`derivative_pathPolynomial_charge_eval_one`), and `expectedQueryCount` when every request costs
one. Order two sees more than the mean. A run that costs one has no pairs. A run that costs zero or
two with equal probability has the same mean cost and half a pair on average.

For a sequence `p.bind f` with an additive price on requests,
[`FreeM.pathPolynomial_bind`](../../PolyFun/PFunctor/Free/Measure/PolynomialBind.lean) sums over the
paths of `p`: each contributes its monomial times the polynomial of the continuation that its result
selects. Its binomial moments split in the same way (`hasseDeriv_pathPolynomial_bind_eval_one`): to
choose `k` paid units, choose some in `p` and the rest in the continuation. If every continuation
that `p` can select has the same polynomial, the sum is an ordinary product
(`pathPolynomial_bind_of_constant`). With unit reward, the expected number of pairs of paid units is
then the sum of the expected pairs within each phase and the product of the two mean costs, which
counts the pairs with one unit on each side of the bind
(`hasseDeriv_two_pathPolynomial_bind_of_constant`). Two phases that each cost one have one pair, and
it comes from this last term. In the [coin
example](../../PolyFunTest/PFunctor/Free/PolynomialBind.lean) a free toss chooses between no paid
requests and two, so the continuation depends on the result and only the first two laws apply. The
number of distinct requests is not an additive price: a repeated request is free only in a semantics
that remembers earlier ones.

The laws take finitely many completed paths, which `FreeM.Path` has when every request has finitely
many answers. A path that stops early stands for every tape of answers that begins with it, so
giving all paths the same weight does not give their probabilities.

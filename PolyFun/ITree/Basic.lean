/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.Basic
public import PolyFun.PFunctor.Resumption
public import PolyFun.Control.Monad.Iter

/-! # Interaction trees

An interaction tree `ITree F α` is a program that interacts with an environment through the
events of `F` and may return a value of type `α`. Each node is a pure leaf that returns a value, a
silent step, or a visible query of an event whose continuation receives the environment's answer.
Because a tree can be infinite, interaction trees represent recursive and impure programs,
including programs that never return. This file defines the type, its one-step view, the
constructors, the corecursor, bind, iteration and the `Monad` and `MonadIter` instances. We follow
the construction of Xia, Zakowski, He, Hur, Malecha, Pierce and Zdancewic [XZHHMPZ20] and adapt
it to Lean 4 and Mathlib.

The constructor view of the Rocq type can be written schematically as follows.

```text
CoInductive itree (E : Type → Type) (R : Type) :=
| Ret (r : R) | Tau (t : itree E R) | Vis {X : Type} (e : E X) (k : X → itree E R).
```

In Lean the event signature is a polynomial functor `F : PFunctor.{uA, uB}`: its positions are
event names and its directions are answer types. The event-name, answer, and return universes are
independent. For `α : Type uα`, the resulting tree lives in `Type (max uA uB uα)`.

## Main definitions

* `ITree.Shape`: the kind of a node without its children: a pure leaf, a silent step, or a query.
* `ITree.Poly`: the raw polynomial `(F + y) + C α` whose M-type carries the trees.
* `ITree.ViewPoly`: the polynomial with positions `ITree.Shape F α`, which presents one layer of
  a tree as a leaf, a silent step, or a query.
* `ITree`: interaction trees over events `F` with leaves of type `α`.
* `ITree.toM`, `ITree.ofM`, `ITree.equivM`: the equivalence with the raw M-type.
* `ITree.pure`, `ITree.step`, `ITree.query`: the constructors.
* `ITree.shape'`: the one-step destructor, the analogue of Rocq's `observe`.
* `ITree.shape`: the head `ITree.Shape` of a tree, without its continuation.
* `ITree.corec`: builds a tree from a coalgebra in the `ITree.ViewPoly` view.
* `ITree.bind`: monadic bind, which continues each leaf `pure r` with `k r`.
* `ITree.iter`: iteration of `β → ITree F (β ⊕ α)`, the `MonadIter` operator.
* `ITree.lift`: a single event as a tree, `lift a = query a pure`.
* `ITree.instMonad`, `ITree.instMonadIter`: the instances built from `pure`, `bind` and `iter`.

## Main statements

* `ITree.bisim`: coinduction: two trees related by a relation that matches their heads and
  relates their children are equal.
* `ITree.corec_unique`: `ITree.corec` is the unique map that commutes with `ITree.shape'`.
* `ITree.shape_cases`: case analysis on the head of a tree, for `Prop`-valued motives.

## Implementation notes

The raw carrier is the M-type (final coalgebra) of the sum `ITree.Poly F α = (F + y) + C α`, with
visible queries first. `ITree F α` is a one-field structure around that carrier, with
definitionally inverse `ITree.toM` and `ITree.ofM` maps. The separate `ITree.ViewPoly F α`
presents each layer of a tree as a pure leaf, a silent step, or a visible query.

Lean 4's `coinductive` keyword (as of v4.36) only builds coinductive *predicates*. There is no
built-in coinductive `Type`. We therefore use `PFunctor.M`, the standard Mathlib construction of
coinductive types. The `partial_fixpoint` machinery is not a substitute either. It needs a
monotone definition in a chain-complete order on the return type. `M F` has no such order, and the
flat order that `partial_fixpoint` falls back on cannot build an infinite tree. Corecursive
functions that produce trees go through `ITree.corec`, which packages `PFunctor.M.corec` and
presents coalgebras through `ITree.ViewPoly`.

The names correspond to those of the Rocq library as follows:

| Rocq               | Lean                                    |
| ------------------ | --------------------------------------- |
| `itree E R`        | `ITree F α`                             |
| `itreeF E R T`     | `(ITree.ViewPoly F α).Obj T`            |
| `RetF` / `Ret`     | `ITree.Shape.pure` / `ITree.pure`       |
| `TauF` / `Tau`     | `ITree.Shape.step` / `ITree.step`       |
| `VisF` / `Vis`     | `ITree.Shape.query` / `ITree.query`     |
| `observe`          | `ITree.shape'`                          |
| `ITree.bind`       | `ITree.bind` (also `>>=`)               |
| `ITree.iter`       | `ITree.iter`                            |
| `ITree.trigger e`  | `ITree.lift`                            |

## References

Xia, Zakowski, He, Hur, Malecha, Pierce and Zdancewic [XZHHMPZ20]; see `REFERENCES.md`.
-/

@[expose] public section

universe u uA uB uα uβ uS uT

namespace ITree

/-! ### Carrier and computational-view polynomial functors -/

/-- One-step view of an ITree node: a pure leaf, a silent step, or a visible
query. Mirrors the constructors of Rocq's `itreeF` (`Core/ITreeDefinition.v`)
without their subtrees, which `ViewPoly` adds. -/
inductive Shape (F : PFunctor.{uA, uB}) (α : Type uα) : Type (max uA uα) where
  /-- A leaf carrying a result of type `α`. (Rocq `RetF`.) -/
  | pure (r : α) : Shape F α
  /-- A silent (`τ`) step. (Rocq `TauF`.) -/
  | step : Shape F α
  /-- A visible event named by `a : F.A`; the continuation will be indexed by
  `F.B a`. (Rocq `VisF`.) -/
  | query (a : F.A) : Shape F α

/-- Computational-view polynomial for one layer of an ITree.

* `A := Shape F α`: which kind of node we are at.
* `B`: the position type encoding the *arity* of each kind of node.
  - `.pure r` has no children (`PEmpty`).
  - `.step` has exactly one child (`PUnit`).
  - `.query a` has children indexed by the answer type `F.B a`. -/
@[reducible]
def ViewPoly (F : PFunctor.{uA, uB}) (α : Type uα) : PFunctor.{max uA uα, uB} where
  A := Shape F α
  B
    | .pure _r => PEmpty.{uB + 1}
    | .step    => PUnit.{uB + 1}
    | .query a => F.B a

/-- The polynomial whose M-type is the raw carrier of `ITree F α`.

Visible queries come first, silent steps second, and return leaves third. This
is definitionally the polynomial expression `(F + y) + C α`. -/
@[reducible]
def Poly (F : PFunctor.{uA, uB}) (α : Type uα) : PFunctor.{max uA uα, uB} :=
  (F + PFunctor.y.{uA, uB}) + PFunctor.C α

/-! ### Raw/computational one-step conversion -/

variable {F : PFunctor.{uA, uB}} {α : Type uα}

/-- Repack an ergonomic `Shape`-based layer as a layer of `(F + y) + C α`. -/
def pack {X : Type uS} : (ViewPoly F α).Obj X → (Poly F α).Obj X
  | .mk (.pure value) _ => .mk (.inr value) PEmpty.elim
  | .mk .step next => .mk (.inl (.inr PUnit.unit)) next
  | .mk (.query position) next => .mk (.inl (.inl position)) next

/-- Unpack a layer of `(F + y) + C α` into the ergonomic `Shape` view. -/
def unpack {X : Type uS} : (Poly F α).Obj X → (ViewPoly F α).Obj X
  | .mk (.inl (.inl position)) next => .mk (.query position) next
  | .mk (.inr value) _ => .mk (.pure value) PEmpty.elim
  | .mk (.inl (.inr _)) next => .mk .step next

@[simp] theorem unpack_pack {X : Type uS} (layer : (ViewPoly F α).Obj X) :
    unpack (pack layer) = layer := by
  rcases layer with ⟨shape, next⟩
  cases shape with
  | pure value => exact PFunctor.Obj.ext rfl (heq_of_eq (funext fun direction => direction.elim))
  | step => rfl
  | query position => rfl

@[simp] theorem pack_unpack {X : Type uS} (layer : (Poly F α).Obj X) :
    pack (unpack layer) = layer := by
  rcases layer with ⟨shape, next⟩
  rcases shape with ⟨position | step⟩ | value
  · rfl
  · cases step
    rfl
  · exact PFunctor.Obj.ext rfl (heq_of_eq (funext fun direction => direction.elim))

/-- The raw sum-polynomial layer is equivalent to the ergonomic ITree view. -/
def viewEquiv {X : Type uS} : (Poly F α).Obj X ≃ (ViewPoly F α).Obj X where
  toFun := unpack
  invFun := pack
  left_inv := pack_unpack
  right_inv := unpack_pack

@[simp] theorem unpack_map {X : Type uS} {Y : Type uT} (f : X → Y)
    (layer : (Poly F α).Obj X) :
    unpack ((Poly F α).map f layer) = (ViewPoly F α).map f (unpack layer) := by
  rcases layer with ⟨shape, next⟩
  rcases shape with ⟨position | step⟩ | value
  · rfl
  · cases step
    rfl
  · exact PFunctor.Obj.ext rfl (heq_of_eq (funext fun direction => direction.elim))

theorem pack_map {X : Type uS} {Y : Type uT} (f : X → Y)
    (layer : (ViewPoly F α).Obj X) :
    pack ((ViewPoly F α).map f layer) = (Poly F α).map f (pack layer) := by
  rcases layer with ⟨shape, next⟩
  cases shape with
  | pure value => exact PFunctor.Obj.ext rfl (heq_of_eq (funext fun direction => direction.elim))
  | step => rfl
  | query position => rfl

end ITree

/-- Interaction trees over events `F : PFunctor.{uA, uB}` with leaves of type
`α : Type uα`, represented by the final coalgebra (M-type) of
`(F + PFunctor.y.{uA, uB}) + PFunctor.C α`.

Event names, event answers, and returned values may live in independent
universes. The resulting tree lives in `Type (max uA uB uα)`.

This is the Lean / Mathlib analogue of Rocq's `itree E R`
(`InteractionTrees/theories/Core/ITreeDefinition.v`). -/
structure ITree (F : PFunctor.{uA, uB}) (α : Type uα) : Type (max uA uB uα) where
  /-- Wrap the raw sum-polynomial M-type as an interaction tree. -/
  ofM ::
  /-- The raw M-type representation of an interaction tree. -/
  toM : PFunctor.M (ITree.Poly F α)

namespace ITree

variable {F : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ}

/-! ### Raw M-type equivalence -/

@[simp] theorem ofM_toM (tree : ITree F α) : ofM tree.toM = tree := rfl

@[simp] theorem toM_ofM (tree : PFunctor.M (Poly F α)) : (ofM tree : ITree F α).toM = tree := rfl

theorem toM_injective : Function.Injective (toM : ITree F α → PFunctor.M (Poly F α)) :=
  fun _ _ equality => congrArg ofM equality

@[simp] theorem toM_inj {left right : ITree F α} : left.toM = right.toM ↔ left = right :=
  toM_injective.eq_iff

@[ext] theorem ext {left right : ITree F α} (h : left.toM = right.toM) : left = right :=
  toM_injective h

/-- The equivalence with the raw M-type of `(F + y) + C α`. Both round trips
hold definitionally by structure eta. -/
def equivM : ITree F α ≃ PFunctor.M (Poly F α) where
  toFun := toM
  invFun := ofM
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivM_apply (tree : ITree F α) : equivM tree = tree.toM := rfl

@[simp] theorem equivM_symm_apply (tree : PFunctor.M (Poly F α)) :
    equivM.symm tree = (ofM tree : ITree F α) := rfl

/-! ### One-step destructor and constructor -/

/-- One-step observation of an ITree in the ergonomic `Shape` view. -/
def shape' (tree : ITree F α) : (ViewPoly F α).Obj (ITree F α) :=
  (ViewPoly F α).map ofM (unpack (PFunctor.M.dest tree.toM))

/-- Repack an observed ITree layer into the raw sum polynomial. -/
def ofShape (layer : (ViewPoly F α).Obj (ITree F α)) : ITree F α :=
  ofM (PFunctor.M.mk (pack ((ViewPoly F α).map toM layer)))

private theorem viewMap_ofM_toM (layer : (ViewPoly F α).Obj (ITree F α)) :
    (ViewPoly F α).map ofM ((ViewPoly F α).map toM layer) = layer := by
  rw [PFunctor.map_map]
  exact (ViewPoly F α).id_map layer

private theorem viewMap_toM_ofM
    (layer : (ViewPoly F α).Obj (PFunctor.M (Poly F α))) :
    (ViewPoly F α).map toM ((ViewPoly F α).map ofM layer) = layer := by
  rw [PFunctor.map_map]
  exact (ViewPoly F α).id_map layer

/-- Destructing a tree assembled from one ergonomic shape layer recovers
that layer. This mirrors the constructor/destructor equation for `PFunctor.M`. -/
@[simp] theorem shape'_ofShape (layer : (ViewPoly F α).Obj (ITree F α)) :
    shape' (ofShape layer) = layer := by
  unfold shape' ofShape
  rw [PFunctor.M.dest_mk, unpack_pack]
  exact viewMap_ofM_toM layer

@[simp] theorem ofShape_shape' (tree : ITree F α) : ofShape (shape' tree) = tree := by
  apply toM_injective
  unfold ofShape shape'
  rw [viewMap_toM_ofM, pack_unpack, PFunctor.M.mk_dest]

/-! ### Smart constructors -/

/-- Build the `.pure` ITree node carrying a result `r : α`. (Rocq `Ret`.) -/
def pure (r : α) : ITree F α :=
  ofShape (.mk (.pure r) PEmpty.elim)

/-- Build the `.step` ITree node: a silent step in front of `t`. (Rocq `Tau`.) -/
def step (t : ITree F α) : ITree F α :=
  ofShape (.mk .step (fun _ => t))

/-- Build the `.query` ITree node: a visible event `a : F.A` together with a
continuation `k : F.B a → ITree F α`. (Rocq `Vis`.) -/
def query (a : F.A) (k : F.B a → ITree F α) : ITree F α :=
  ofShape (.mk (.query a) k)

/-- One-step shape view of an ITree, dropping the continuation. The full data
remains accessible via `shape'`. -/
def shape (t : ITree F α) : Shape F α :=
  (shape' t).fst

@[simp] theorem shape'_pure (r : α) : shape' (pure (F := F) r) = .mk (.pure r) PEmpty.elim := by
  rw [pure, shape'_ofShape]

@[simp] theorem shape'_step (t : ITree F α) : shape' (step t) = .mk .step (fun _ => t) := by
  rw [step, shape'_ofShape]

@[simp] theorem shape'_query (a : F.A) (k : F.B a → ITree F α) :
    shape' (query a k) = .mk (.query a) k :=
  shape'_ofShape _

@[simp] theorem shape_pure (r : α) : shape (pure (F := F) r) = .pure r := by
  rw [shape, shape'_pure, PFunctor.Obj.fst_mk]

@[simp] theorem shape_step (t : ITree F α) : shape (step t) = .step := by
  rw [shape, shape'_step, PFunctor.Obj.fst_mk]

@[simp] theorem shape_query (a : F.A) (k : F.B a → ITree F α) : shape (query a k) = .query a := by
  rw [shape, shape'_query, PFunctor.Obj.fst_mk]

/-! ### Corecursion and coinduction -/

/-- Build an ITree from a coalgebra stated in the ergonomic `Shape` view. -/
def corec {S : Type uS} (next : S → (ViewPoly F α).Obj S) (seed : S) : ITree F α :=
  ofM (PFunctor.M.corec (fun state => pack (next state)) seed)

@[simp] theorem toM_corec {S : Type uS} (next : S → (ViewPoly F α).Obj S) (seed : S) :
    (corec next seed).toM = PFunctor.M.corec (fun state => pack (next state)) seed := rfl

theorem shape'_corec_apply {S : Type uS} (next : S → (ViewPoly F α).Obj S) (seed : S) :
    shape' (corec next seed) =
      .mk ((next seed).fst) (fun direction => corec next ((next seed).snd direction)) := by
  unfold shape' corec
  rw [PFunctor.M.dest_corec]
  rcases h : next seed with ⟨shape, children⟩
  cases shape with
  | pure value => exact PFunctor.Obj.ext rfl (heq_of_eq (funext fun direction => direction.elim))
  | step => rfl
  | query position => rfl

theorem shape'_corec_eq {S : Type uS} {shape : (ViewPoly F α).A}
    {children : (ViewPoly F α).B shape → S}
    (next : S → (ViewPoly F α).Obj S) (seed : S)
    (h : next seed = .mk shape children) :
    shape' (corec next seed) = .mk shape (fun direction => corec next (children direction)) := by
  rw [shape'_corec_apply, h]
  rfl

/-- Recover the raw destructor by repacking `shape'` and unwrapping its children. -/
theorem pack_shape' (tree : ITree F α) :
    pack ((ViewPoly F α).map toM (shape' tree)) = PFunctor.M.dest tree.toM := by
  unfold shape'
  rw [viewMap_toM_ofM, pack_unpack]

/-- The computational destructor is injective. -/
theorem eq_of_shape'_eq {left right : ITree F α} (h : shape' left = shape' right) :
    left = right := by
  apply toM_injective
  apply PFunctor.M.eq_of_dest_eq
  rw [← pack_shape' left, ← pack_shape' right, h]

@[simp] theorem shape'_inj {left right : ITree F α} :
    shape' left = shape' right ↔ left = right :=
  ⟨eq_of_shape'_eq, fun h => h ▸ rfl⟩

/-- Coinduction stated entirely through the ergonomic ITree destructor. -/
theorem bisim (R : ITree F α → ITree F α → Prop)
    (step : ∀ left right, R left right → ∃ shape leftNext rightNext,
      shape' left = .mk shape leftNext ∧ shape' right = .mk shape rightNext ∧
        ∀ direction, R (leftNext direction) (rightNext direction)) :
    ∀ left right, R left right → left = right := by
  intro left right hrel
  apply toM_injective
  refine PFunctor.Resumption.bisim (p := F + PFunctor.y.{uA, uB})
    (fun x y => R (ofM x) (ofM y)) ?_ hrel
  intro rawLeft rawRight hraw
  obtain ⟨shape, leftNext, rightNext, hleft, hright, hnext⟩ :=
    step (ofM rawLeft) (ofM rawRight) hraw
  have hleftRaw : PFunctor.M.dest rawLeft =
      pack ((ViewPoly F α).map toM (.mk shape leftNext)) := by
    rw [← pack_shape' (ofM rawLeft), hleft]
  have hrightRaw : PFunctor.M.dest rawRight =
      pack ((ViewPoly F α).map toM (.mk shape rightNext)) := by
    rw [← pack_shape' (ofM rawRight), hright]
  have hl := congrArg (PFunctor.Resumption.unpack (p := F + PFunctor.y.{uA, uB})) hleftRaw
  have hr := congrArg (PFunctor.Resumption.unpack (p := F + PFunctor.y.{uA, uB})) hrightRaw
  cases shape with
  | pure value => exact .pure value hl hr
  | step =>
    exact .query (.inr PUnit.unit) (fun d => (leftNext d).toM) (fun d => (rightNext d).toM)
      hl hr hnext
  | query position =>
    exact .query (.inl position) (fun d => (leftNext d).toM) (fun d => (rightNext d).toM)
      hl hr hnext

/-- One step of an equality proof for two families of trees indexed by the same state.
Equal trees close the proof. Matching silent steps or queries pass it to the next state,
which can depend on the answer. -/
inductive BisimStep {S : Type uS} (left right : S → ITree F α) :
    ITree F α → ITree F α → Prop where
  | refl (t : ITree F α) : BisimStep left right t t
  | step (s : S) : BisimStep left right (ITree.step (left s)) (ITree.step (right s))
  | query (a : F.A) (next : F.B a → S) :
      BisimStep left right (ITree.query a fun b => left (next b))
        (ITree.query a fun b => right (next b))

/-- Prove equality by matching the constructors at each state. Both trees must take
each silent step together. -/
theorem bisim_of_step {S : Type uS} (left right : S → ITree F α)
    (h : ∀ s, BisimStep left right (left s) (right s)) (s : S) : left s = right s := by
  refine bisim (fun x y => BisimStep left right x y) ?_ _ _ (h s)
  intro x y hxy
  cases hxy with
  | refl =>
      rcases he : shape' x with ⟨a, k⟩
      exact ⟨a, k, k, rfl, rfl, fun _ => .refl _⟩
  | step i => exact ⟨.step, _, _, shape'_step _, shape'_step _, fun _ => h i⟩
  | query a next => exact ⟨.query a, _, _, shape'_query _ _, shape'_query _ _, fun b => h (next b)⟩

/-- Finality of `ITree.corec` in the computational view. -/
theorem corec_unique {S : Type uS} (next : S → (ViewPoly F α).Obj S)
    (f : S → ITree F α)
    (hf : ∀ state, shape' (f state) = (ViewPoly F α).map f (next state)) :
    f = corec next := by
  have hraw : (fun state => (f state).toM) =
      PFunctor.M.corec (fun state => pack (next state)) := by
    apply PFunctor.M.corec_unique
    intro state
    rw [← pack_shape' (f state), hf, pack_map, pack_map, PFunctor.map_map]
    rfl
  funext state
  apply toM_injective
  exact congrFun hraw state

/-- Corecursing from `shape'` reconstructs the original tree. -/
@[simp] theorem corec_shape' (tree : ITree F α) : corec shape' tree = tree := by
  have h := corec_unique (F := F) (α := α) shape' id
    (fun current => (ViewPoly F α).id_map (shape' current) |>.symm)
  exact (congrFun h tree).symm

/-- Relational comparison of two ITree corecursors. -/
theorem corec_eq_corec {S : Type uS} {T : Type uT}
    (leftStep : S → (ViewPoly F α).Obj S)
    (rightStep : T → (ViewPoly F α).Obj T)
    (R : S → T → Prop) (leftSeed : S) (rightSeed : T)
    (hseed : R leftSeed rightSeed)
    (hstep : ∀ left right, R left right → ∃ shape leftNext rightNext,
      leftStep left = .mk shape leftNext ∧ rightStep right = .mk shape rightNext ∧
        ∀ direction, R (leftNext direction) (rightNext direction)) :
    corec leftStep leftSeed = corec rightStep rightSeed := by
  let Srel : ITree F α → ITree F α → Prop := fun left right =>
    ∃ leftState rightState, R leftState rightState ∧
      left = corec leftStep leftState ∧ right = corec rightStep rightState
  refine bisim Srel ?_ _ _ ⟨leftSeed, rightSeed, hseed, rfl, rfl⟩
  rintro left right ⟨leftState, rightState, hrel, rfl, rfl⟩
  obtain ⟨shape, leftNext, rightNext, hleft, hright, hnext⟩ :=
    hstep leftState rightState hrel
  refine ⟨shape, fun direction => corec leftStep (leftNext direction),
    fun direction => corec rightStep (rightNext direction), ?_, ?_, ?_⟩
  · exact shape'_corec_eq leftStep leftState hleft
  · exact shape'_corec_eq rightStep rightState hright
  · exact fun direction => ⟨leftNext direction, rightNext direction, hnext direction, rfl, rfl⟩

/-! ### Destructor-injectivity helpers -/

/-- A tree whose `shape'` exposes a `.pure` head is that pure leaf. The
direction continuation over the empty fiber is irrelevant. -/
theorem eq_pure_of_dest {t : ITree F α} {r : α}
    {c : (ViewPoly F α).B (.pure r) → ITree F α}
    (h : shape' t = .mk (.pure r) c) : t = pure r := by
  apply eq_of_shape'_eq
  rw [h, shape'_pure]
  change ((.mk (.pure r) c) : (ViewPoly F α).Obj _) = .mk (.pure r) PEmpty.elim
  congr 1
  funext z
  exact z.elim

/-- A tree whose `shape'` exposes a `.step` head is a silent step in
front of its unique subtree. -/
theorem eq_step_of_dest {t : ITree F α} {c : (ViewPoly F α).B .step → ITree F α}
    (h : shape' t = .mk .step c) : t = step (c PUnit.unit) := by
  apply eq_of_shape'_eq
  rw [h, shape'_step]

/-- A tree whose `shape'` exposes a `.query a` head is that visible
query with its continuation. -/
theorem eq_query_of_dest {t : ITree F α} {a : F.A}
    {c : (ViewPoly F α).B (.query a) → ITree F α}
    (h : shape' t = .mk (.query a) c) : t = query a c := by
  apply eq_of_shape'_eq
  rw [h, shape'_query]

/-- Case analysis on the head of a tree, for `Prop`-valued motives: a pure leaf, a silent step, or
a visible query. Use it as `induction t using ITree.shape_cases`; it is not registered as the
default eliminator, since `ITree` is a structure whose own `cases` stays available. -/
@[elab_as_elim]
theorem shape_cases {motive : ITree F α → Prop} (t : ITree F α)
    (pure : ∀ r, motive (pure r)) (step : ∀ t', motive (step t'))
    (query : ∀ a k, motive (query a k)) : motive t := by
  rcases h : shape' t with ⟨r | _ | a, c⟩
  · rw [eq_pure_of_dest h]; exact pure r
  · rw [eq_step_of_dest h]; exact step _
  · rw [eq_query_of_dest h]; exact query a c

/-- Substitute a tree at every return, preserving visible and silent events. -/
def bind (t : ITree F α) (k : α → ITree F β) : ITree F β :=
  ofM (PFunctor.Resumption.bind (p := F + PFunctor.y.{uA, uB}) t.toM (fun a => (k a).toM))

/-! ### Iteration via `ITree.corec`

The Rocq `iter` (`Core/ITreeDefinition.v:192-194`) is

```coq
CoFixpoint iter body i :=
  Tau (body i >>= fun rj => match rj with
                            | inl j => iter body j
                            | inr r => Ret r end).
```

Lean has no native guardedness checker, so the natural recursive form is
rejected by both `structural_recursion` and `partial_fixpoint`. We therefore
push the recursion into `ITree.corec` with state `ITree F (β ⊕ α)`: at each step
we peel off one node and convert leaves of the form `.pure (.inl j)` into a
silent step followed by a fresh `body j` call. -/

/-- Step transformer used by `iter`. -/
def iterStep (body : β → ITree F (β ⊕ α)) :
    ITree F (β ⊕ α) → (ViewPoly F α).Obj (ITree F (β ⊕ α))
  | t =>
      match shape' t with
      | .mk (.pure (.inl j)) _ => .mk .step (fun _ => body j)
      | .mk (.pure (.inr r)) _ => .mk (.pure r) PEmpty.elim
      | .mk .step c => .mk .step (fun u => c u)
      | .mk (.query a) c => .mk (.query a) (fun b => c b)

/-- Iteration combinator. `iter body init` repeatedly invokes
`body : β → ITree F (β ⊕ α)`; intermediate `Sum.inl j` results restart the
loop on `j`, intermediate `Sum.inr r` results terminate with `r`.

A silent step guards each restart and makes the corecursion productive (Rocq `ITree.iter`). -/
def iter (body : β → ITree F (β ⊕ α)) (init : β) : ITree F α :=
  corec (iterStep body) (body init)

/-! ### Lifting events -/

/-- Lift a single event `a : F.A` into an ITree, returning the answer
unchanged. (Rocq `ITree.trigger`.) -/
def lift (a : F.A) : ITree F (F.B a) :=
  query a pure

/-! ### Monad and `MonadIter` instances -/

/-- The monad of interaction trees: `pure` is `ITree.pure` and `bind` is `ITree.bind`. Its
monad laws hold as equalities (`ITree.instLawfulMonad`, in `PolyFun/ITree/Bisim/Bind.lean`). -/
instance instMonad : Monad (ITree F) where
  pure := pure
  bind := bind

/-- Iteration on interaction trees: `iterM` is `ITree.iter`, which guards each continued loop
iteration with a silent step. -/
instance instMonadIter : MonadIter (ITree F) where
  iterM := iter

/-- The monadic bind of an interaction tree is `ITree.bind`; use this to move from `do`-notation
to the equational theory stated on `bind`. -/
theorem bind_eq_bind {β : Type uα} (t : ITree F α) (k : α → ITree F β) : t >>= k = bind t k :=
  rfl

/-- The monadic `pure` of an interaction tree is `ITree.pure`; use this to move from `do`-notation
to the equational theory stated on `pure`. -/
theorem pure_eq_pure (r : α) : (Pure.pure r : ITree F α) = pure r :=
  rfl

/-- The monadic iteration of an interaction tree is `ITree.iter`; use this to move from `iterM`
to the equational theory stated on `iter`. -/
theorem iterM_eq_iter {β : Type uα} (body : β → ITree F (β ⊕ α)) (init : β) :
    iterM body init = iter body init :=
  rfl

@[simp] theorem shape'_iter (body : β → ITree F (β ⊕ α)) (init : β) : shape' (iter body init) =
      shape' (corec (iterStep body) (body init)) := rfl

@[simp] theorem shape_lift (a : F.A) :
    shape (α := no_index (F.B a)) (lift (F := F) a) = .query a := by
  rw [lift, shape_query]

end ITree

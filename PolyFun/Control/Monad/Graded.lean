/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.PUnit
public import PolyFun.Control.Monad.Indexed

/-!
# Graded monads

A **graded monad** is a family of types
`F : M → Type → Type`, indexed by a monoid `M`, with two operations:
- `gpure : α → F 1 α`
- `gbind : F i α → (α → F j β) → F (i * j) β`

The monad laws hold up to the monoid laws on the index. The index of a computation records the
effect it performs, and `gbind` multiplies the effects of its two parts. Graded monads arise
whenever `bind` accumulates such an annotation, for example in effect systems, session types and
resource tracking. This file defines graded monads, their laws, lifts from a base monad and
graded monad transformers. It also gives the trivial grading of an ordinary monad and the indexed
monad of a graded monad over a group.

The literature has several related but distinct generalizations of monads:

- **Graded monad** (Katsumata 2014, Fujii, Katsumata and Melliès 2016): `F : M → Type → Type`
  over a monoid `M`. The index tracks accumulated effects. This file formalizes this notion.
- **Atkey's indexed monad** [Atk09]: `M : I → I → Type → Type` with
  `return : α → M i i α` and `bind : M i j α → (α → M j k β) → M i k β`. The two indices track
  pre- and post-conditions, which makes this a monad in the functor category `[I, Type]`. See
  `PolyFun/Control/Monad/Indexed.lean`.
- **Relative monad** (Altenkirch, Chapman and Uustalu 2010/2015): drops the requirement that the
  monad be an endofunctor. This is orthogonal to grading. See `PolyFun/Control/Monad/Relative.lean`.

The Haskell community sometimes uses "indexed monad" for what this file calls a graded monad.
The two notions are related. When the grading monoid is a group `G`, a graded monad `F` gives
the indexed monad `GradedMonad.IxF F i j α := F (i⁻¹ * j) α`. Conversely, for each fixed index
`i`, the computations `M i i` of an indexed monad form an ordinary monad, that is, a graded monad
over the trivial monoid.

## Main definitions

- `GradedMonad`: the type class of graded monads, with `gpure` and `gbind`.
- `LawfulGradedMonad`: the monad laws, with `▸` casts along the monoid identities and
  associativity.
- `LawfulGradedMonad'`: the same laws stated with `HEq` instead of `▸`.
- `GradedMonad.ofMonad`: every `Monad` is a `GradedMonad` over `Unit`, the trivial grading.
- `GradedMonadLift`: a lift from a base monad into a graded monad at the identity index.
- `GradedMonadT`: graded monad transformers.
- `GradedMonad.IxF`, `GradedMonad.toIndexedMonad`: the indexed monad of a graded monad over a
  group.

## Implementation notes

The monoid laws (`one_mul`, `mul_one`, `mul_assoc`) are propositional rather than definitional
equalities. The graded monad laws therefore use `▸` (that is, `Eq.mpr`) to transport terms
between types that are propositionally but not definitionally equal. This is the standard
approach in type-theoretic treatments of graded monads (see for example Orchard, Wadler and
Eades 2019), and `LawfulDijkstraMonad` in `PolyFun/Control/Monad/Dijkstra.lean` uses the same
pattern.

## References

- Katsumata, S. (2014). *Parametric effect monads and semantics of effect systems*. POPL.
- Fujii, S., Katsumata, S., Melliès, P.-A. (2016). *Towards a formal theory of graded monads*.
  FOSSACS.
- Orchard, D., Wadler, P., Eades, H. (2019). *Unifying graded and parameterised monads*.
- [Atk09] in `REFERENCES.md`: Atkey, *Parameterised notions of computation*.
-/
@[expose] public section

universe u v w

/-! ## Core definitions -/

/-- A graded monad over a monoid `M`. The type family `F : M → Type u → Type v` supports
`gpure` at the identity element and `gbind` that multiplies the indices.

Every ordinary `Monad` is a `GradedMonad Unit` (see `GradedMonad.ofMonad`). -/
class GradedMonad (M : Type w) [Monoid M] (F : M → Type u → Type v) where
  /-- Embed a pure value at the identity index. -/
  gpure {α : Type u} : α → F 1 α
  /-- Sequentially compose two graded computations, multiplying indices. -/
  gbind {α β : Type u} {i j : M} : F i α → (α → F j β) → F (i * j) β

export GradedMonad (gpure gbind)

namespace GradedMonad

variable {M : Type w} [Monoid M] {F : M → Type u → Type v} [GradedMonad M F]

/-- Graded functor map, derived from `gpure` and `gbind`.

Note: the result has index `i * 1` (not `i`), since `gbind` multiplies indices and `gpure`
contributes index `1`. A `LawfulGradedMonad` guarantees `i * 1 = i` propositionally. -/
def gmap {α β : Type u} {i : M} (f : α → β) (x : F i α) : F (i * 1) β :=
  gbind x (fun a => gpure (f a))

/-- Sequence two graded computations, discarding the first result. -/
def gseq {α β : Type u} {i j : M} (x : F i α) (y : F j β) : F (i * j) β :=
  gbind x (fun _ => y)

end GradedMonad

/-! ## Laws -/

/-- Laws for a graded monad: the monad laws hold up to the monoid identities and associativity,
using `▸` to transport across these propositional equalities.

Compare with `LawfulDijkstraMonad`, which uses the same `▸` pattern for the base monad laws. -/
class LawfulGradedMonad (M : Type w) [Monoid M] (F : M → Type u → Type v)
    [GradedMonad M F] : Prop where
  /-- Left identity: `gbind (gpure a) f` equals `f a` up to `1 * j = j`. -/
  gpure_gbind {α β : Type u} {j : M} (a : α) (f : α → F j β) :
    one_mul j ▸ gbind (gpure a) f = f a
  /-- Right identity: `gbind x gpure` equals `x` up to `i * 1 = i`. -/
  gbind_gpure {α : Type u} {i : M} (x : F i α) :
    mul_one i ▸ gbind x (gpure (M := M)) = x
  /-- Associativity: nested `gbind` reassociates up to `(i * j) * k = i * (j * k)`. -/
  gbind_assoc {α β γ : Type u} {i j k : M} (x : F i α)
      (f : α → F j β) (g : β → F k γ) :
    mul_assoc i j k ▸ gbind (gbind x f) g = gbind x (fun a => gbind (f a) g)

export LawfulGradedMonad (gpure_gbind gbind_gpure gbind_assoc)

attribute [simp] gpure_gbind gbind_gpure gbind_assoc

/-! ## Trivial grading: every monad is a graded monad over `Unit` -/

namespace GradedMonad

/-- Every `Monad` is a `GradedMonad` over the trivial monoid `Unit`,
with `gpure = pure` and `gbind = bind`. -/
instance ofMonad (m : Type u → Type v) [Monad m] :
    GradedMonad Unit (fun _ => m) where
  gpure := pure
  gbind x f := x >>= f

end GradedMonad

namespace LawfulGradedMonad

/-- The trivial grading of a lawful monad is a lawful graded monad. -/
instance ofLawfulMonad (m : Type u → Type v)
    [Monad m] [LawfulMonad m] :
    LawfulGradedMonad Unit (fun _ => m) where
  gpure_gbind a f := by simp [gpure, gbind]
  gbind_gpure x := by simp [gpure, gbind]
  gbind_assoc x f g := by simp [gbind, bind_assoc]

end LawfulGradedMonad

/-! ## Graded monad lifting -/

/-- Lifting from a base monad `m` into a graded monad `F` at the identity index.
This is the graded analogue of `MonadLift`: it embeds an `m`-computation as a graded
computation with trivial (identity) grade. -/
class GradedMonadLift (m : Type u → Type v) (M : Type w) [Monoid M]
    (F : M → Type u → Type v) where
  /-- Lift a base monad computation to the identity grade. -/
  glift {α : Type u} : m α → F 1 α

export GradedMonadLift (glift)

namespace GradedMonadLift

/-- The trivial grading has a trivial lift (the identity). -/
instance self (m : Type u → Type v) :
    GradedMonadLift m Unit (fun _ => m) where
  glift := id

end GradedMonadLift

/-! ## Graded monad transformers -/

/-- A graded monad transformer `t`: for every monad `m`, `glift` embeds an `m`-computation into
`t m` at the identity index. The class carries only the lift. The graded monad structure on
`t m` is a separate `GradedMonad M (t m)` instance. -/
class GradedMonadT (M : Type w) [Monoid M]
    (t : (Type u → Type v) → M → Type u → Type v) where
  /-- Lift a base monad computation into the graded monad transformer at the identity index. -/
  glift {m : Type u → Type v} [Monad m] {α : Type u} : m α → t m 1 α

/-! ## HEq variants of the laws

These are sometimes more convenient to work with than the `▸` versions, since `HEq` avoids
explicit transport. The two formulations are equivalent, because each cast is along an equation
of indices. This file proves the direction from `LawfulGradedMonad` to `LawfulGradedMonad'`
(`LawfulGradedMonad'.ofLawfulGradedMonad`). -/

/-- `HEq`-based laws for graded monads. Equivalent to `LawfulGradedMonad` but avoids explicit
`▸` transport. -/
class LawfulGradedMonad' (M : Type w) [Monoid M] (F : M → Type u → Type v)
    [GradedMonad M F] : Prop where
  /-- Left identity: `gbind (gpure a) f` is heterogeneously equal to `f a`. -/
  gpure_gbind {α β : Type u} {j : M} (a : α) (f : α → F j β) :
    HEq (gbind (gpure a) f) (f a)
  /-- Right identity: `gbind x gpure` is heterogeneously equal to `x`. -/
  gbind_gpure {α : Type u} {i : M} (x : F i α) :
    HEq (gbind x (gpure (M := M))) x
  /-- Associativity: nested `gbind`s reassociate, up to heterogeneous equality. -/
  gbind_assoc {α β γ : Type u} {i j k : M} (x : F i α)
      (f : α → F j β) (g : β → F k γ) :
    HEq (gbind (gbind x f) g) (gbind x (fun a => gbind (f a) g))

namespace LawfulGradedMonad'

variable {M : Type w} [Monoid M] {F : M → Type u → Type v} [GradedMonad M F]

private theorem heq_of_subst_eq {α : Sort _} {P : α → Sort _} {a b : α}
    {x : P a} {y : P b} (h : a = b) (heq : h ▸ x = y) : HEq x y := by
  subst h; exact heq_of_eq heq

/-- The `▸` laws of a `LawfulGradedMonad` imply its `HEq` laws. -/
instance ofLawfulGradedMonad
    [h : LawfulGradedMonad M F] : LawfulGradedMonad' M F where
  gpure_gbind a f :=
    heq_of_subst_eq (P := fun m => F m _) (one_mul _) (LawfulGradedMonad.gpure_gbind a f)
  gbind_gpure x :=
    heq_of_subst_eq (P := fun m => F m _) (mul_one _) (LawfulGradedMonad.gbind_gpure x)
  gbind_assoc x f g :=
    heq_of_subst_eq (P := fun m => F m _) (mul_assoc _ _ _)
      (LawfulGradedMonad.gbind_assoc x f g)

end LawfulGradedMonad'

/-! ## Graded monad → Indexed monad (over a group)

When the grading monoid is a **group** `G`, every graded monad `F : G → Type → Type` gives rise
to an indexed monad `GradedMonad.IxF F i j α := F (i⁻¹ * j) α`.

The group structure is essential: `ipure` needs `i⁻¹ * i = 1` (left inverse), and `ibind`
needs `(i⁻¹ * j) * (j⁻¹ * k) = i⁻¹ * k` (cancellation). For a mere monoid this construction is
not available. In general, graded monads and indexed monads are parallel generalizations. -/

namespace GradedMonad

variable {G : Type w} [Group G] {F : G → Type u → Type v} [GradedMonad G F]

/-- The indexed monad type family derived from a graded monad over a group:
`IxF F i j α := F (i⁻¹ * j) α`. -/
abbrev IxF (F : G → Type u → Type v) (i j : G) (α : Type u) : Type v :=
  F (i⁻¹ * j) α

/-- A graded monad over a group `G` gives rise to an indexed monad via
`IxF F i j α := F (i⁻¹ * j) α`. -/
instance toIndexedMonad : IndexedMonad G (IxF F) where
  ipure {α i} a := by
    change F (i⁻¹ * i) α
    rw [inv_mul_cancel]
    exact gpure a
  ibind {α β i j k} x f := by
    change F (i⁻¹ * k) β
    have hij : i⁻¹ * k = i⁻¹ * j * (j⁻¹ * k) := by
      rw [mul_assoc, ← mul_assoc j, mul_inv_cancel, one_mul]
    rw [hij]
    exact gbind x f

end GradedMonad

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.WP

/-!
# Restricting the answers of an interface

`P.restrict allows` is the interface with the positions of `P` and, at a position `a`, only the
answers `b` with `allows a b`. Including those answers back into `P.B a` is a lens
`Lens.restrict P allows : Lens P (P.restrict allows)`. It is the identity on positions, and
therefore vertical in the sense of `PFunctor.Lens.IsVertical`. Its maps of directions are
injective. `x.restrict allows` relabels a program along it: each call keeps its position, and its
continuation is cut down to the allowed answers. Restriction commutes with `pure` and with bind
(`restrict_pure`, `restrict_bind`). A smaller restriction is a further relabelling
along `Lens.restrictInclusion` (`FreeM.mapLens_restrictInclusion`), and a restriction that admits
every answer relabels back to the original program along `Lens.unrestrict`
(`FreeM.mapLens_unrestrict`).

A fold over the restricted program is a fold over the original whose spec reads the continuation
only at allowed answers (`FreeM.wpFold_mapLens`). The demonic reading over the restricted program
is `demonicUnder allows` (`wpFold_demonic_restrict_iff`), and the budget, roll and worst-case
readings restricted to allowed answers are the plain readings of the restricted program
(`isChargeBoundUnder_iff_restrict`, `isRollBoundUnder_iff_restrict`,
`costUnder_eq_cost_restrict`).

The values a program can return along allowed answers, `FreeM.reachableUnder allows`, are the
support of the restricted program under the exact `MonadAttach` structure of `FreeM`
(`support_restrict`). The return predicate and the judgment `MonadAttach.AllOutputs` of the
restricted program read the same way (`canReturn_restrict_iff`, `allOutputs_restrict_iff`). This
follows from reachability through a relabelled program (`reachableUnder_mapLens`): an answer of the
target admitted at the relabelled position admits its image in the source.

## Main definitions

- `PFunctor.restrict`: the interface whose answers at `a` are those admitted by `allows a`.
- `PFunctor.Lens.restrict`: the inclusion of the allowed answers, as a lens from `P` to its
  restriction.
- `PFunctor.Lens.restrictInclusion`: the inclusion of a smaller restriction into a larger one.
- `PFunctor.Lens.unrestrict`: the lens back to `P` from a restriction that admits every answer.
- `PFunctor.FreeM.restrict`: relabel a program along `Lens.restrict`.

## Main statements

- `PFunctor.FreeM.restrict_pure`, `PFunctor.FreeM.restrict_bind`: restriction commutes with `pure`
  and with bind.
- `PFunctor.FreeM.wpFold_demonic_restrict_iff`: the demonic reading of the restricted program is
  the demonic reading over allowed answers.
- `PFunctor.FreeM.support_restrict`, `PFunctor.FreeM.canReturn_restrict_iff`,
  `PFunctor.FreeM.allOutputs_restrict_iff`: the support, the return predicate and the judgment
  `MonadAttach.AllOutputs` of the restricted program are reachability and leaf contracts along
  allowed answers.
- `PFunctor.FreeM.mapLens_restrictInclusion`: a smaller restriction is the larger one relabelled
  along the inclusion.
- `PFunctor.FreeM.mapLens_unrestrict`: a restriction that admits every answer relabels back to the
  original program.
-/

@[expose] public section

universe uA uB uA₂ uB₂ v

namespace PFunctor

/-- The interface with the positions of `P` and, at a position `a`, the answers admitted by
`allows`. -/
def restrict (P : PFunctor.{uA, uB}) (allows : (a : P.A) → P.B a → Prop) : PFunctor.{uA, uB} :=
  ⟨P.A, fun a => {b : P.B a // allows a b}⟩

/-- The inclusion of the allowed answers, as a lens from `P` to its restriction: positions are
fixed and an allowed answer is sent to itself. -/
def Lens.restrict (P : PFunctor.{uA, uB}) (allows : (a : P.A) → P.B a → Prop) :
    Lens P (P.restrict allows) :=
  id ⇆ fun _ b => b.val

/-- The inclusion of the answers admitted by `allows'` among those admitted by `allows`, as a lens
between the two restrictions of `P`. -/
def Lens.restrictInclusion (P : PFunctor.{uA, uB}) {allows allows' : (a : P.A) → P.B a → Prop}
    (h : ∀ a b, allows' a b → allows a b) : Lens (P.restrict allows) (P.restrict allows') :=
  id ⇆ fun a b => ⟨b.val, h a b.val b.property⟩

/-- When `allows` admits every answer, the lens from its restriction back to `P`. -/
def Lens.unrestrict (P : PFunctor.{uA, uB}) {allows : (a : P.A) → P.B a → Prop}
    (h : ∀ a b, allows a b) : Lens (P.restrict allows) P :=
  id ⇆ fun a b => ⟨b, h a b⟩

namespace FreeM

variable {P : PFunctor.{uA, uB}} {α β : Type v}

/-- A program relabelled along the inclusion of the allowed answers: each call keeps its position,
and its continuation is cut down to the answers admitted by `allows`. -/
protected def restrict (allows : (a : P.A) → P.B a → Prop) (x : FreeM P α) :
    FreeM (P.restrict allows) α :=
  x.mapLens (Lens.restrict P allows)

/-- Restricting to the answers admitted by `allows'` is restricting to those admitted by `allows`,
then relabelling along the inclusion. -/
theorem mapLens_restrictInclusion {allows allows' : (a : P.A) → P.B a → Prop}
    (h : ∀ a b, allows' a b → allows a b) (x : FreeM P α) :
    (x.restrict allows).mapLens (Lens.restrictInclusion P h) = x.restrict allows' := by
  simp only [FreeM.restrict, mapLens_mapLens]
  rfl

/-- A restriction that admits every answer, relabelled back to `P`, is the original program. -/
theorem mapLens_unrestrict {allows : (a : P.A) → P.B a → Prop} (h : ∀ a b, allows a b)
    (x : FreeM P α) : (x.restrict allows).mapLens (Lens.unrestrict P h) = x := by
  simp only [FreeM.restrict, mapLens_mapLens]
  exact mapLens_id x

/-- The demonic reading of the restricted program is the demonic reading over allowed answers. -/
theorem wpFold_demonic_restrict_iff (allows : (a : P.A) → P.B a → Prop) (x : FreeM P α)
    (post : α → Prop) :
    wpFold (OpSpec.demonic (P.restrict allows)) (x.restrict allows) post ↔
      wpFold (OpSpec.demonicUnder allows) x post := by
  rw [FreeM.restrict, wpFold_mapLens]
  induction x with
  | pure a => exact Iff.rfl
  | lift_bind a r ih =>
    exact ⟨fun h b hb => (ih b).1 (h ⟨b, hb⟩), fun h b => (ih b.val).2 (h b.val b.property)⟩

@[simp]
theorem restrict_pure (allows : (a : P.A) → P.B a → Prop) (a : α) :
    (pure a : FreeM P α).restrict allows = pure a :=
  rfl

@[simp]
theorem restrict_bind (allows : (a : P.A) → P.B a → Prop) (x : FreeM P α) (f : α → FreeM P β) :
    (x >>= f).restrict allows = x.restrict allows >>= fun a => (f a).restrict allows :=
  mapLens_bind' _ x f

/-- The support of the restricted program is the set of values the program can return along
allowed answers. -/
@[simp]
theorem support_restrict (allows : (a : P.A) → P.B a → Prop) (x : FreeM P α) :
    MonadAttach.support (x.restrict allows) = x.reachableUnder allows := by
  rw [← reachable_eq_support, reachable, FreeM.restrict, reachableUnder_mapLens]
  congr 1
  funext a b
  exact propext ⟨fun ⟨d, _, hd⟩ => hd ▸ d.property, fun h => ⟨⟨b, h⟩, trivial, rfl⟩⟩

/-- The restricted program can return a value exactly when the program can return it along
allowed answers. -/
theorem canReturn_restrict_iff (allows : (a : P.A) → P.B a → Prop) (x : FreeM P α) (a : α) :
    MonadAttach.CanReturn (x.restrict allows) a ↔ a ∈ x.reachableUnder allows := by
  rw [← MonadAttach.mem_support, support_restrict]

/-- Every value the restricted program can return satisfies `post` exactly when every leaf the
program reaches along allowed answers does. -/
theorem allOutputs_restrict_iff (allows : (a : P.A) → P.B a → Prop) (post : α → Prop)
    (x : FreeM P α) :
    MonadAttach.AllOutputs post (x.restrict allows) ↔ x.LeavesSatisfyUnder allows post := by
  rw [MonadAttach.allOutputs_iff_forall_support, support_restrict,
    leavesSatisfyUnder_iff_forall_reachable]

end FreeM

end PFunctor

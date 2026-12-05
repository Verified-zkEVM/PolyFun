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
(`restrict_pure`, `restrict_bind`).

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
- `PFunctor.FreeM.restrict`: relabel a program along `Lens.restrict`.

## Main statements

- `PFunctor.FreeM.restrict_pure`, `PFunctor.FreeM.restrict_bind`: restriction commutes with `pure`
  and with bind.
- `PFunctor.FreeM.wpFold_demonic_restrict_iff`: the demonic reading of the restricted program is
  the demonic reading over allowed answers.
- `PFunctor.FreeM.reachableUnder_mapLens`: reachability through a program relabelled along a lens.
- `PFunctor.FreeM.support_restrict`, `PFunctor.FreeM.canReturn_restrict_iff`,
  `PFunctor.FreeM.allOutputs_restrict_iff`: the support, the return predicate and the judgment
  `MonadAttach.AllOutputs` of the restricted program are reachability and leaf contracts along
  allowed answers.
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
  id ⇆ fun _ b => b.1

namespace FreeM

variable {P : PFunctor.{uA, uB}} {α β : Type v}

/-- A program relabelled along the inclusion of the allowed answers: each call keeps its position,
and its continuation is cut down to the answers admitted by `allows`. -/
protected def restrict (allows : (a : P.A) → P.B a → Prop) (x : FreeM P α) :
    FreeM (P.restrict allows) α :=
  x.mapLens (Lens.restrict P allows)

/-- The demonic reading of the restricted program is the demonic reading over allowed answers. -/
theorem wpFold_demonic_restrict_iff (allows : (a : P.A) → P.B a → Prop) (x : FreeM P α)
    (post : α → Prop) :
    wpFold (OpSpec.demonic (P.restrict allows)) (x.restrict allows) post ↔
      wpFold (OpSpec.demonicUnder allows) x post := by
  rw [FreeM.restrict, wpFold_mapLens]
  induction x with
  | pure a => exact Iff.rfl
  | lift_bind a r ih =>
    exact ⟨fun h b hb => (ih b).1 (h ⟨b, hb⟩), fun h b => (ih b.1).2 (h b.1 b.2)⟩

@[simp]
theorem restrict_pure (allows : (a : P.A) → P.B a → Prop) (a : α) :
    (pure a : FreeM P α).restrict allows = pure a :=
  rfl

@[simp]
theorem restrict_bind (allows : (a : P.A) → P.B a → Prop) (x : FreeM P α) (f : α → FreeM P β) :
    (x >>= f).restrict allows = x.restrict allows >>= fun a => (f a).restrict allows :=
  mapLens_bind' _ x f

/-- The values a relabelled program can return along the answers `allowsQ` of the target are those
the program can return along the answers that some admitted answer of the target is sent to. -/
theorem reachableUnder_mapLens {Q : PFunctor.{uA₂, uB₂}} (l : Lens P Q)
    (allowsQ : (a : Q.A) → Q.B a → Prop) (x : FreeM P α) :
    (x.mapLens l).reachableUnder allowsQ =
      x.reachableUnder fun a b => ∃ d, allowsQ (l.toFunA a) d ∧ l.toFunB a d = b := by
  ext result
  change wpFold _ _ _ ↔ wpFold _ _ _
  rw [wpFold_mapLens]
  refine iff_of_eq (congrArg (wpFold · x _) (funext₂ fun a k => propext ?_))
  exact ⟨fun ⟨d, hd, hk⟩ => ⟨_, ⟨d, hd, rfl⟩, hk⟩, fun ⟨_, ⟨d, hd, rfl⟩, hk⟩ => ⟨d, hd, hk⟩⟩

/-- The support of the restricted program is the set of values the program can return along
allowed answers. -/
@[simp]
theorem support_restrict (allows : (a : P.A) → P.B a → Prop) (x : FreeM P α) :
    MonadAttach.support (x.restrict allows) = x.reachableUnder allows := by
  rw [← reachable_eq_support, reachable, FreeM.restrict, reachableUnder_mapLens]
  congr 1
  funext a b
  exact propext ⟨fun ⟨d, _, hd⟩ => hd ▸ d.2, fun h => ⟨⟨b, h⟩, trivial, rfl⟩⟩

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

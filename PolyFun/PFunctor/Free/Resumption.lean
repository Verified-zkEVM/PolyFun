/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Basic
public import PolyFun.PFunctor.Resumption

/-!
# Embedding free programs into resumptions

This file embeds the initial algebra `FreeM p β` into the final coalgebra `Resumption p β`
from `PolyFun/PFunctor/Resumption.lean`. The embedding reads a well-founded tree as a
resumption, whose type also allows infinite trees. Each step is a call or a return. The
embedding is injective and preserves returns and binds. At a fixed result universe it gives the
monad homomorphism and the `MonadLift (FreeM p) (Resumption p)` instance.

## Main definitions

- `PFunctor.FreeM.toResumption`: embed a well-founded program by preserving its calls and
  returns at every step.
- `PFunctor.FreeM.toResumptionHom`: the embedding as a monad homomorphism.

## Main statements

- `PFunctor.FreeM.toResumption_bind`: the embedding sends `FreeM.bind` to `Resumption.bind`.
- `PFunctor.FreeM.toResumption_injective`: the embedding is injective.

## Implementation notes

The embedding lives in its own file, which imports both the free monad and resumptions. This
keeps the resumption API independent of the free monad.
-/

@[expose] public section

universe uA uB uA₂ uB₂ uα uβ

namespace PFunctor.FreeM

variable {p : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ}

/-- Embed a well-founded free program into a resumption by preserving its calls and returns. -/
def toResumption : FreeM p α → Resumption p α
  | .pure value => Resumption.pure value
  | .liftBind position next =>
      Resumption.query position fun direction => toResumption (next direction)

@[simp] theorem toResumption_pure (value : α) :
    toResumption (pure value : FreeM p α) = Resumption.pure value := rfl

theorem toResumption_liftBind (position : p.A)
    (next : p.B position → FreeM p α) :
    toResumption (FreeM.liftBind position next) =
      Resumption.query position fun direction => toResumption (next direction) := rfl

theorem dest_toResumption_pure (value : α) :
    Resumption.dest (toResumption (pure value : FreeM p α)) = Sum.inl value := rfl

theorem dest_toResumption_lift_bind (position : p.A)
    (next : p.B position → FreeM p α) :
    Resumption.dest (toResumption ((FreeM.lift position).bind next)) =
      Sum.inr (.mk position (fun direction => toResumption (next direction))) := by
  change Resumption.dest (Resumption.query position (fun d => toResumption (next d))) = _
  rw [Resumption.dest_query]

theorem dest_toResumption_liftBind (position : p.A)
    (next : p.B position → FreeM p α) :
    Resumption.dest (toResumption (FreeM.liftBind position next)) =
      Sum.inr (.mk position (fun direction => toResumption (next direction))) :=
  dest_toResumption_lift_bind position next

@[simp] theorem toResumption_bind (program : FreeM p α) (k : α → FreeM p β) :
    toResumption (FreeM.bind program k) =
      Resumption.bind (toResumption program) (fun value => toResumption (k value)) := by
  induction program with
  | pure value =>
      change toResumption (k value) =
        Resumption.bind (Resumption.pure value) (fun result => toResumption (k result))
      rw [Resumption.pure_bind]
  | lift_bind position next ih =>
      change toResumption
          (FreeM.liftBind position (fun direction => FreeM.bind (next direction) k)) =
        Resumption.bind
          (Resumption.query position fun direction => toResumption (next direction))
          (fun value => toResumption (k value))
      rw [toResumption_liftBind, Resumption.bind_query]
      congr 1
      funext direction
      exact ih direction

@[simp] theorem toResumption_map (f : α → β) (program : FreeM p α) :
    toResumption (FreeM.map f program) = Resumption.map f (toResumption program) := by
  induction program with
  | pure value =>
      change Resumption.pure (f value) = Resumption.map f (Resumption.pure value)
      rw [Resumption.map_pure]
  | lift_bind position next ih =>
      change toResumption
          (FreeM.liftBind position (fun direction => FreeM.map f (next direction))) =
        Resumption.map f
          (Resumption.query position fun direction => toResumption (next direction))
      rw [toResumption_liftBind, Resumption.map_query]
      congr 1
      funext direction
      exact ih direction

@[simp] theorem toResumption_mapLens {q : PFunctor.{uA₂, uB₂}}
    (lens : Lens p q) (program : FreeM p α) :
    toResumption (program.mapLens lens) =
      Resumption.mapLens lens (toResumption program) := by
  induction program with
  | pure value => simp
  | lift_bind position next ih =>
      change Resumption.query (lens.toFunA position)
        (fun d => toResumption ((next (lens.toFunB position d)).mapLens lens)) =
        Resumption.mapLens lens (Resumption.query position (fun d => toResumption (next d)))
      rw [Resumption.mapLens_query]
      congr 1
      funext direction
      exact ih (lens.toFunB position direction)

/-- Two free programs with equal resumption images are equal. -/
theorem toResumption_injective : Function.Injective (toResumption (p := p) (α := α)) := by
  intro left
  induction left with
  | pure value =>
      intro right h
      cases right with
      | pure value' =>
          have hdest := congrArg Resumption.dest h
          simp only [dest_toResumption_pure] at hdest
          cases hdest
          rfl
      | liftBind position next =>
          have hdest := congrArg Resumption.dest h
          change Sum.inl value = Sum.inr
            (Sigma.mk position (fun direction => toResumption (next direction)) :
              p.Obj (Resumption p α)) at hdest
          exact (Sum.inl_ne_inr hdest).elim
  | lift_bind position next ih =>
      intro right h
      cases right with
      | pure value =>
          have hdest := congrArg Resumption.dest h
          change (Sum.inr
            (Sigma.mk position (fun direction => toResumption (next direction)) :
              p.Obj (Resumption p α))) =
            Sum.inl value at hdest
          exact (Sum.inr_ne_inl hdest).elim
      | liftBind position' next' =>
          have hdest := Sum.inr.inj (congrArg Resumption.dest h)
          have hposition : position = position' := (PFunctor.Obj.mk.inj hdest).1
          cases hposition
          have hnext : (fun direction => toResumption (next direction)) =
              fun direction => toResumption (next' direction) :=
            eq_of_heq (PFunctor.Obj.mk.inj hdest).2
          apply congrArg (FreeM.liftBind position)
          funext direction
          exact ih direction (congrFun hnext direction)

section MonadHom

variable {p : PFunctor.{uA, uB}}

/-- The embedding of free programs as a monad homomorphism. -/
def toResumptionHom : FreeM p →ᵐ Resumption p where
  toFun _ := toResumption
  toFun_pure' _ := rfl
  toFun_bind' := toResumption_bind

@[simp] theorem toResumptionHom_apply (program : FreeM p α) :
    toResumptionHom program = toResumption program := rfl

/-- The embedding is the canonical lift from `FreeM p` to `Resumption p`.
`Resumption p` is an abbreviation of an M-type, so the elaborator does not insert this lift on
its own: write `liftM program`. Composed with the lift into `ITree p`, it does lift `FreeM p`
programs into `ITree p` automatically. -/
instance : MonadLift (FreeM p) (Resumption p) where
  monadLift := toResumption

instance : LawfulMonadLift (FreeM p) (Resumption p) where
  monadLift_pure _ := rfl
  monadLift_bind := toResumption_bind

@[simp] theorem monadLift_eq_toResumption (program : FreeM p α) :
    (monadLift program : Resumption p α) = toResumption program := rfl

end MonadHom

end PFunctor.FreeM

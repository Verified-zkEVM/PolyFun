/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.Control.Monad.Support

/-!
# Exact Support: Instances and Lift Transport

This module computes `CanReturn` for common monads and transports support judgments along
lawful lifts. For example, an `ExceptT` result is reachable when its `Except.ok` is reachable
in the base monad. A `WriterT` result is reachable when the base monad can return it paired
with some log.

`Id`, `Option`, `Except`, and `SetM` have exact support. Over a lawful base with exact support,
`OptionT`, `ExceptT`, and `WriterT` also have exact support (with a monoid of logs for `WriterT`).
For support at a given initial state or reader environment, see
`PolyFun.Control.Monad.Support.Indexed`.

## Main definitions

- `MonadAttach.toMonadLiftT`: the support map as a monad lift into `SetM`, for local use.
- `MonadAttach.instMonadAttachSetM`: the attachment of `SetM`, whose return predicate is set
  membership.
- `MonadAttach.instMonadAttachWriterT`: the attachment of `WriterT`, under which a value is a
  possible output when the base run can return it with some log.
- `MonadAttach.instExactMonadAttachOptionT` gives exact support over a lawful exact base.
- `MonadAttach.instExactMonadAttachExceptT` gives exact support over a lawful exact base.
- `MonadAttach.instExactMonadAttachWriterT` gives exact support over a lawful exact base with
  a monoid for the log.

## Main statements

- `MonadAttach.toLawfulMonadLiftT`: under exact support, `MonadAttach.toMonadLiftT` preserves
  `pure` and `bind`.
With lawful monads and lawful attachment on both sides of a lawful lift:

- `MonadAttach.support_liftM_subset` includes the lift's support in the source support.
- `MonadAttach.allOutputs_liftM` transfers a universal output property to the lift.
- `MonadAttach.someOutput_of_someOutput_liftM` transfers an existential output property back
  to the source.

For the transformer instances:

- `MonadAttach.OptionT.canReturn_iff` characterizes returns by `some` results of the base run.
- `MonadAttach.ExceptT.canReturn_iff` characterizes returns by `Except.ok` results of the base run.
- `MonadAttach.mem_support_writerT_iff` characterizes returns by base-run pairs with some log.
-/

@[expose] public section

universe u v w

namespace MonadAttach

variable {m : Type u → Type v} {α β : Type u}

/-! ## Using support as a monad lift

Use `MonadAttach.support` for the set of possible outputs. When an API takes a
`MonadLiftT m SetM`, install `toMonadLiftT m` locally to use support as that lift.
Exact support gives the lift its monad laws because it sends `pure` to a singleton and
`bind` to the union of the continuations' supports over reachable inputs. The local instance
keeps this choice of lift scoped to the code using it.

For a free program, `PFunctor.FreeM.support_eq_liftM_univ` computes support by folding
into `SetM` with every response allowed at each call. The fold uses the same universe for
the result and the interface's response types. `MonadAttach.support` also applies when those
universes differ. -/

/-- The support map packaged for local use as a monad lift into `SetM`. -/
@[instance_reducible]
def toMonadLiftT (m : Type u → Type v) [MonadAttach m] :
    MonadLiftT m SetM where
  monadLift x := (support x : SetM _)

/-- Exact support makes `toMonadLiftT` preserve `pure` and `bind`. -/
theorem toLawfulMonadLiftT (m : Type u → Type v) [Monad m] [LawfulMonad m] [MonadAttach m]
    [ExactMonadAttach m] :
    letI := toMonadLiftT m
    LawfulMonadLiftT m SetM :=
  letI := toMonadLiftT m
  { monadLift_pure := fun a => support_pure a
    monadLift_bind := fun x f => support_bind x f }

/-! ## Transport along a monad lift

With lawful attachment on both monads, every output of a lawful lift is an output of the
source computation. Thus `AllOutputs` and `NoOutput` transfer from source to target, while
a `SomeOutput` witness transfers from target to source.

The inclusion can be strict. Evaluating a `ReaderT Bool Id` computation at `false` preserves
`pure` and `bind`. Reading the environment can return either Boolean in the source.
Evaluating that read at `false` gives the single output `false`. -/

section Transport

variable {m : Type u → Type v} {n : Type u → Type w} {α : Type u}
variable [Monad m] [LawfulMonad m] [MonadAttach m] [LawfulMonadAttach m]
variable [Monad n] [LawfulMonad n] [MonadAttach n] [LawfulMonadAttach n]
variable [MonadLiftT m n] [LawfulMonadLiftT m n]

/-- Lifting cannot create possible outputs. The set form of core's
`LawfulMonadAttach.canReturn_liftM_imp'`. -/
theorem support_liftM_subset (x : m α) : support (liftM x : n α) ⊆ support x :=
  fun _ h => LawfulMonadAttach.canReturn_liftM_imp' h

/-- A demonic guarantee survives lifting: the lifted computation has no outputs the
original did not have, so a property of all of the original's outputs holds of all of
the lift's. -/
theorem allOutputs_liftM {p : α → Prop} {x : m α} (h : AllOutputs p x) :
    AllOutputs p (liftM x : n α) :=
  fun a ha => h a (support_liftM_subset x ha)

/-- Dually, an angelic fact about the lift transfers back to the original. -/
theorem someOutput_of_someOutput_liftM {p : α → Prop} {x : m α}
    (h : SomeOutput p (liftM x : n α)) : SomeOutput p x :=
  h.imp fun _ ⟨ha, hp⟩ => ⟨support_liftM_subset x ha, hp⟩

/-- And a "never" guarantee survives lifting. -/
theorem noOutput_liftM {p : α → Prop} {x : m α} (h : NoOutput p x) :
    NoOutput p (liftM x : n α) :=
  fun a ha => h a (support_liftM_subset x ha)

end Transport

/-! ## Base instances

The instances below extend core's attachment instances for `Id`, `Option`, `Except`, `OptionT`,
and `ExceptT` with exact support. For Mathlib's `SetM`, the return predicate is set membership. -/

section Instances

/-- Specialize core's `ExceptT` attachment to `max u u = u`. This lets instance search match
a base monad whose input universe is a single universe parameter `u`. -/
instance instMonadAttachExceptT {ε : Type u} {m : Type u → Type v} [Monad m]
    [MonadAttach m] : MonadAttach (ExceptT ε m) :=
  instMonadAttachExceptTOfMonad.{u, u, v}

/-- The powerset monad is its own support. -/
instance instMonadAttachSetM : MonadAttach SetM where
  CanReturn s a := a ∈ SetM.run s
  attach _ := (Set.univ : Set _)

/-- `SetM` attachment is lawful: its return predicate is exactly set membership. -/
instance instLawfulMonadAttachSetM : LawfulMonadAttach SetM where
  map_attach {_ x} := by
    change Subtype.val '' (Set.univ : Set {a // a ∈ SetM.run x}) = x
    ext a
    simp [SetM.run]
  canReturn_map_imp {_ _ _ _} h := by
    obtain ⟨z, -, hz⟩ := h
    exact hz ▸ z.property

/-- `Id` has exact support: its only possible output is its value. -/
instance instExactMonadAttachId : ExactMonadAttach Id where
  canReturn_pure _ := rfl
  canReturn_bind h h' := by
    simp only [CanReturn, Id.run] at *
    subst h
    exact h'

/-- `Option` has exact support: `some a` can return `a`, and `none` returns nothing. -/
instance instExactMonadAttachOption : ExactMonadAttach Option where
  canReturn_pure _ := rfl
  canReturn_bind {_ _ _ _ _ _} h h' := by
    simp only [CanReturn] at *
    subst h
    simpa using h'

/-- `Except ε` has exact support: `Except.ok a` can return `a`, and an error returns nothing. -/
instance instExactMonadAttachExcept {ε : Type u} : ExactMonadAttach (Except ε) where
  canReturn_pure _ := rfl
  canReturn_bind ha hb := by cases ha; exact hb

/-- `SetM` has exact support: the possible outputs are the members of the set. -/
instance instExactMonadAttachSetM : ExactMonadAttach SetM where
  canReturn_pure _ := rfl
  canReturn_bind {_ _ _ _ a _} ha hb := Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, hb⟩⟩

variable {m : Type u → Type v} [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]

/-- Over a lawful base with exact support, `OptionT` has exact support. -/
instance instExactMonadAttachOptionT : ExactMonadAttach (OptionT m) where
  canReturn_pure {α} a := by
    change CanReturn ((pure a : OptionT m α)).run (some a)
    rw [OptionT.run_pure]
    exact ExactMonadAttach.canReturn_pure _
  canReturn_bind {α β x f a b} h h' := by
    change CanReturn ((x >>= f : OptionT m β)).run (some b)
    have hrun : ((x >>= f : OptionT m β)).run = x.run >>= fun o =>
        match o with
        | some c => (f c).run
        | none => pure none := rfl
    rw [hrun]
    exact ExactMonadAttach.canReturn_bind (a := some a) h h'

/-- Over a lawful base with exact support, `ExceptT` has exact support. -/
instance instExactMonadAttachExceptT {ε : Type u} : ExactMonadAttach (ExceptT ε m) where
  canReturn_pure {α} a := by
    change CanReturn ((pure a : ExceptT ε m α)).run (Except.ok a)
    rw [ExceptT.run_pure]
    exact ExactMonadAttach.canReturn_pure _
  canReturn_bind {α β x f a b} h h' := by
    change CanReturn ((x >>= f : ExceptT ε m β)).run (Except.ok b)
    have hrun : ((x >>= f : ExceptT ε m β)).run = x.run >>= fun e =>
        match e with
        | Except.ok c => (f c).run
        | Except.error e => pure (Except.error e) := rfl
    rw [hrun]
    exact ExactMonadAttach.canReturn_bind (a := Except.ok a) h h'

/-! ### Per-monad unfoldings

The `canReturn_iff` lemmas unfold reachability by definition. The set equalities describe
whole supports, including the empty support of `none` and `Except.error`. -/

section Unfoldings

variable {α : Type u}

@[simp, grind =]
theorem Id.canReturn_iff {x : Id α} {a : α} : CanReturn x a ↔ x.run = a :=
  Iff.rfl

@[simp]
theorem Id.support_eq_singleton (x : Id α) : support x = {x.run} := by
  ext a
  rw [mem_support, Id.canReturn_iff, Set.mem_singleton_iff]
  exact eq_comm

@[simp, grind =]
theorem Option.canReturn_iff {x : Option α} {a : α} : CanReturn x a ↔ x = some a :=
  Iff.rfl

@[simp, grind =]
theorem Option.support_some (a : α) : support (some a) = {a} := by
  ext b
  rw [mem_support, Option.canReturn_iff, Set.mem_singleton_iff]
  exact ⟨fun h => (Option.some.inj h).symm, fun h => by rw [h]⟩

@[simp, grind =]
theorem Option.support_none : support (none : Option α) = ∅ := by
  ext b
  rw [mem_support, Option.canReturn_iff]
  simp

@[simp, grind =]
theorem Except.canReturn_iff {ε : Type u} {x : Except ε α} {a : α} :
    CanReturn x a ↔ x = Except.ok a :=
  Iff.rfl

@[simp, grind =]
theorem Except.support_ok {ε : Type u} (a : α) : support (Except.ok a : Except ε α) = {a} := by
  ext b
  rw [mem_support, Except.canReturn_iff, Set.mem_singleton_iff]
  exact ⟨fun h => (Except.ok.inj h).symm, fun h => by rw [h]⟩

@[simp, grind =]
theorem Except.support_error {ε : Type u} (e : ε) :
    support (Except.error e : Except ε α) = ∅ := by
  ext b
  rw [mem_support, Except.canReturn_iff]
  simp

@[simp, grind =]
theorem SetM.canReturn_iff {x : SetM α} {a : α} : CanReturn x a ↔ a ∈ SetM.run x :=
  Iff.rfl

@[simp]
theorem SetM.support_eq_run (x : SetM α) : support x = SetM.run x :=
  Set.ext fun _ => Iff.rfl

variable {m : Type u → Type v} [Monad m] [MonadAttach m]

@[simp, grind =]
theorem OptionT.canReturn_iff {x : OptionT m α} {a : α} :
    CanReturn x a ↔ some a ∈ support x.run :=
  Iff.rfl

@[simp, grind =]
theorem ExceptT.canReturn_iff {ε : Type u} {x : ExceptT ε m α} {a : α} :
    CanReturn x a ↔ Except.ok a ∈ support x.run :=
  Iff.rfl

end Unfoldings

/-! ### The writer transformer

The support of `x : WriterT ω m α` contains values of type `α`.
Membership means that some log `w` accompanies the value in `support x.run`. Use the latter
set of pairs for a property that depends on which log a particular value produced.

In a bind, the continuation receives the first value and starts its own log. Thus witnesses
for the two logs can be chosen independently once the intermediate value is fixed. -/

section WriterT

variable {m : Type u → Type v} [Monad m] [MonadAttach m]
variable {ω : Type u}

/-- A `WriterT` computation can return `a` when its base run can return `a` with some log. -/
instance instMonadAttachWriterT : MonadAttach (WriterT ω m) where
  CanReturn x a := ∃ w, CanReturn x.run (a, w)
  attach x := WriterT.mk <|
    (fun p => (⟨p.val.1, ⟨p.val.2, p.property⟩⟩, p.val.2)) <$> MonadAttach.attach x.run

theorem mem_support_writerT_iff {x : WriterT ω m α} {a : α} :
    a ∈ support x ↔ ∃ w, (a, w) ∈ support x.run :=
  Iff.rfl

theorem mem_support_of_run_writerT {x : WriterT ω m α} {a : α} {w : ω}
    (h : (a, w) ∈ support x.run) : a ∈ support x :=
  ⟨w, h⟩

variable [LawfulMonad m] [Monoid ω]

/-- With a monoid for the log, `WriterT` has weakly lawful attachment over a lawful monad
with weakly lawful attachment. -/
instance instWeaklyLawfulMonadAttachWriterT [WeaklyLawfulMonadAttach m] :
    WeaklyLawfulMonadAttach (WriterT ω m) where
  map_attach {α x} := by
    refine WriterT.ext _ _ ?_
    rw [WriterT.run_map]
    have hrun : (MonadAttach.attach x : WriterT ω m (Subtype (CanReturn x))).run
        = (fun p : Subtype (CanReturn x.run) =>
            ((⟨p.val.1, ⟨p.val.2, p.property⟩⟩ : Subtype (CanReturn x)), p.val.2))
          <$> MonadAttach.attach x.run := rfl
    rw [hrun, Functor.map_map]
    simpa [Function.comp_def] using WeaklyLawfulMonadAttach.map_attach (m := m) (x := x.run)

/-- With a monoid for the log, `WriterT` has lawful attachment over a lawful monad with
lawful attachment. -/
instance instLawfulMonadAttachWriterT [LawfulMonadAttach m] :
    LawfulMonadAttach (WriterT ω m) where
  canReturn_map_imp {α P x a} h := by
    obtain ⟨w, hw⟩ := h
    rw [WriterT.run_map] at hw
    obtain ⟨q, -, hqa⟩ := LawfulMonadAttach.canReturn_map_imp' hw
    obtain ⟨⟨v, hv⟩, w'⟩ := q
    cases hqa
    exact hv

/-- Over a base monad with exact support, `pure` witnesses the unit log. For `bind`, a
prefix log `w₁` and a continuation log `w₂` witness the combined log `w₁ * w₂`. -/
instance instExactMonadAttachWriterT [ExactMonadAttach m] : ExactMonadAttach (WriterT ω m) where
  canReturn_pure {α} a := ⟨1, ExactMonadAttach.canReturn_pure _⟩
  canReturn_bind {α β x f a b} h h' := by
    obtain ⟨w₁, hw₁⟩ := h
    obtain ⟨w₂, hw₂⟩ := h'
    refine ⟨w₁ * w₂, ?_⟩
    change CanReturn (x.run >>= fun p => (fun q => (q.1, p.2 * q.2)) <$> (f p.1).run) (b, w₁ * w₂)
    refine ExactMonadAttach.canReturn_bind (a := (a, w₁)) hw₁ ?_
    have hmem : ((b, w₂) : β × ω) ∈ support (f a).run := hw₂
    have himg := Set.mem_image_of_mem (fun q : β × ω => (q.1, w₁ * q.2)) hmem
    rwa [← support_map] at himg

end WriterT

end Instances

end MonadAttach

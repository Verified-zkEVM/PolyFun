/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Handler.Normalization

/-!
# Handler normalization examples

Regression canaries for the `handler_nf` simp set. The concrete example uses
two distinguishable answers and state updates, so swapping the answer and
state components, choosing the wrong branch, or dropping a state update
changes the observed result.
-/

@[expose] public section

namespace PFunctor.Handler.Normalization.Examples

abbrev Query : PFunctor.{0, 0} := Bool y^ Nat

def answerAndAdvance : Handler.Stateful Option Nat Query where
  toFun query state :=
    Bool.rec (some (state + 20, state + 2))
      (some (state + 10, state + 1)) query

def twoQueries : FreeM Query (Nat × Nat) :=
  FreeM.liftBind true fun first =>
    FreeM.liftBind false fun second =>
      pure (first, second)

/-- `handler_nf` normalizes nested free-handler execution through the base
effect while preserving branch selection and state handoff. -/
example : answerAndAdvance.run twoQueries 3 = some ((13, 24), 6) := by
  simp only [handler_nf, twoQueries]
  rfl

/-- The single-query equation fires on the concrete monomial interface, whose direction type
`Query.B query` reduces to `Nat` at reducible transparency. -/
example {m : Type → Type} [Monad m] [LawfulMonad m]
    (h : Handler.Stateful m Nat Query) (query : Query.A) (state : Nat) :
    h.run (FreeM.lift query) state = (h query).run state := by
  simp only [handler_nf]

/-- The direct `liftBind` and derived `bind` normalization paths agree. -/
example {m : Type → Type} [Monad m] [LawfulMonad m] {S α : Type}
    (h : Handler.Stateful m S Query)
    (query : Bool) (next : Nat → FreeM Query α) (state : S) :
    h.run (FreeM.lift query >>= next) state =
      (h query).run state >>= fun result => h.run (next result.1) result.2 := by
  simp only [handler_nf]

/-- Transformer run equations are part of the same explicit normal form. -/
example {m : Type → Type} [Monad m] {S α β : Type} (x : StateT S m α)
    (next : α → StateT S m β) (state : S) :
    (x >>= next).run state =
      x.run state >>= fun result => (next result.1).run result.2 := by
  simp only [handler_nf]

example {m : Type → Type} {α β ω : Type} [Monad m] [Monoid ω]
    (x : WriterT ω m α)
    (next : α → WriterT ω m β) :
    (x >>= next).run =
      x.run >>= fun result =>
        (fun output => (output.1, result.2 * output.2)) <$> (next result.1).run := by
  simp only [handler_nf]

section
variable {m : Type → Type} [Monad m] [LawfulMonad m]

example (n : Nat) :
    (show StateT Nat m Bool from do
      let k ← get
      if k < 3 then
        set (k + 1)
        return true
      else return false).run n = (if n < 3 then pure (true, n + 1) else pure (false, n)) := by
  simp only [handler_nf]

example (n : Nat) :
    (show StateT Nat m Bool from do modify (· + 1); return true).run n = pure (true, n + 1) := by
  simp only [handler_nf]

example (n : Nat) : ((· + 1) <$> (get : StateT Nat m Nat)).run n = pure (n + 1, n) := by
  simp only [handler_nf]

example (n : Nat) (x : m Bool) :
    (show StateT Nat m Bool from do
      let b ← StateT.lift x
      set (n + 1)
      return b).run n = ((x >>= fun b => pure (b, n)) >>= fun p => pure (p.1, n + 1)) := by
  simp only [handler_nf]

example (n : Nat) : (getModify (· + 1) : StateT Nat m Nat).run n = pure (n, n + 1) := by
  simp only [handler_nf]

example (n : Nat) : (pure (· + 1) <*> (get : StateT Nat m Nat)).run n = pure (n + 1, n) := by
  simp only [handler_nf]

example (o : Option Nat) (s : Nat) :
    (match o with
      | some k => set k
      | none => pure ⟨⟩ : StateT Nat m PUnit).run s = pure (⟨⟩, o.getD s) := by
  cases o <;> simp only [handler_nf] <;> rfl

example (c : Prop) [Decidable c] :
    (if c then MonadWriter.tell [1] else pure ⟨⟩ : WriterT (List Nat) m PUnit).run =
      (if c then pure (⟨⟩, [1]) else pure (⟨⟩, ∅)) := by
  simp only [handler_nf]

example (x : m Nat) :
    (liftM x : WriterT (List Bool) m Nat).run = (fun a => (a, ∅)) <$> x := by
  simp only [handler_nf]

example {p : Prop} [Decidable p] (x : p → WriterT (List Nat) m Nat)
    (y : ¬p → WriterT (List Nat) m Nat) :
    (if h : p then x h else y h).run = if h : p then (x h).run else (y h).run := by
  simp only [handler_nf]

example {p : Prop} [Decidable p] (x : p → StateT Nat m Nat) (y : ¬p → StateT Nat m Nat) (s : Nat) :
    (if h : p then x h else y h).run s = if h : p then (x h).run s else (y h).run s := by
  simp only [handler_nf]

end

end PFunctor.Handler.Normalization.Examples

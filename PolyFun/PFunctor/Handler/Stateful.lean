/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Handler.Free

/-!
# Stateful monadic handlers

`PFunctor.Handler.Stateful m S q` abbreviates `Handler (StateT S m) q`. At a query
`a : q.A`, the handler takes the current state and produces an `m (q.B a × S)`. Returning
the pair in one computation keeps each answer with its own successor state. For example, a
handler in `Option` can fail before producing either, and a branching handler can give each
possible answer a different successor.

For pure steps, `Responder.equivStateful` packages the same data as a responder: at a given
state its answers form a section of `q`, and its next-state function takes the chosen query.
For general `m`, interpreting just the chosen query can perform effects. Collecting answers
to all queries in advance would require additional structure on `m`.

`h.run x s` threads the state through the requests actually made by `x`. To run a program
over another interface, `reindex` accepts an implementation of each source request as a free
program of target requests. Those requests share the same handler state. The last state of
one implementation becomes the initial state for the next (`run_reindex`).

The primitive `run_pure` and `run_liftBind` equations need only `Monad m`.
Equations that identify derived `FreeM` operations, including `run_lift`,
`run_bind`, and the reindexing laws, require `LawfulMonad m`.
-/

@[expose] public section

universe u uA uA' uA'' v

namespace PFunctor
namespace Handler

namespace Stateful

variable {m : Type u → Type v} {S : Type u} [Monad m]
variable {P : PFunctor.{uA, u}} {Q : PFunctor.{uA', u}}
variable {R : PFunctor.{uA'', u}}

/-- Lift a stateless monadic handler into a stateful handler that preserves the
state. -/
@[simps]
def lift (h : Handler m P) : Stateful m S P where
  toFun query := StateT.lift (h query)

/-- Interpret a free program from `state`, returning its value and final handler state in `m`.
At each request the answer selects the continuation and its paired state is passed to that
continuation (`run_liftBind`). -/
def run (h : Stateful m S P) {α : Type u}
    (program : FreeM P α) (state : S) : m (α × S) :=
  (program.liftM h).run state

@[simp]
theorem run_pure (h : Stateful m S P) {α : Type u}
    (value : α) (state : S) :
    h.run (pure value : FreeM P α) state = pure (value, state) :=
  rfl

@[simp]
theorem run_lift [LawfulMonad m] (h : Stateful m S P)
    (query : P.A) (state : S) :
    h.run (α := no_index (P.B query)) (FreeM.lift query) state = (h query).run state := by
  change (FreeM.liftM h (FreeM.lift query)).run state = _
  rw [FreeM.liftM_lift]

theorem run_liftBind (h : Stateful m S P)
    {α : Type u} (query : P.A) (next : P.B query → FreeM P α)
    (state : S) :
    h.run (FreeM.liftBind query next) state =
      (h query).run state >>= fun result => h.run (next result.1) result.2 := by
  change (FreeM.liftM h (FreeM.lift query >>= next)).run state =
    (h query).run state >>= fun result =>
      (FreeM.liftM h (next result.1)).run result.2
  rw [FreeM.liftM_lift_bind, StateT.run_bind]

/-- Executing a bind first executes the prefix, then continues from its value
and final state. -/
theorem run_bind [LawfulMonad m] (h : Stateful m S P)
    {α β : Type u} (program : FreeM P α) (next : α → FreeM P β)
    (state : S) :
    h.run (program >>= next) state =
      h.run program state >>= fun result => h.run (next result.1) result.2 := by
  rw [run, FreeM.liftM_bind, StateT.run_bind]
  rfl

/-- Reindex an effectful stateful handler contravariantly along a free handler.
Each source query runs its finite target program against `h`. -/
def reindex (implementation : Handler (FreeM Q) P)
    (h : Stateful m S Q) : Stateful m S P where
  toFun query state := h.run (implementation query) state

@[simp]
theorem reindex_apply (implementation : Handler (FreeM Q) P)
    (h : Stateful m S Q) (query : P.A) (state : S) :
    (h.reindex implementation query).run state =
      h.run (implementation query) state :=
  rfl

/-- Running a reindexed handler is the same as first translating the whole
program by the free handler and then running the target handler. -/
theorem run_reindex [LawfulMonad m]
    (implementation : Handler (FreeM Q) P) (h : Stateful m S Q)
    {α : Type u} (program : FreeM P α) (state : S) :
    (h.reindex implementation).run program state =
      h.run (program.liftM implementation) state :=
  congrArg (fun computation => computation.run state)
    (FreeM.liftM_comp program implementation h).symm

@[simp]
theorem reindex_id [LawfulMonad m] (h : Stateful m S P) :
    h.reindex (Handler.id P) = h := by
  ext query state
  change h.run (FreeM.lift query) state = (h query).run state
  exact run_lift h query state

/-- Stateful-handler reindexing is contravariantly functorial in categorical
free-handler composition order. -/
theorem reindex_comp [LawfulMonad m]
    (second : Handler (FreeM R) Q)
    (first : Handler (FreeM Q) P)
    (h : Stateful m S R) :
    (h.reindex second).reindex first = h.reindex (second.comp first) := by
  ext query state
  exact run_reindex second h (first query) state

end Stateful
end Handler
end PFunctor

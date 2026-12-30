/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Bound
public import PolyFun.PFunctor.Free.Support

/-!
# Executing dependent handler substitution in explicit phases

Substituting a handler `impl : (a : P.A) → FreeM Q (P.B a)` into a program `x : FreeM P α` gives
the program `x.liftM impl` over the inner interface `Q`. This file runs that substitution on an
explicit machine. The dispatcher suspends the caller while the handler for its call runs, then
resumes the caller with the handler's typed answer. Entering a handler and returning from it are
administrative transitions. The handler's queries over `Q` stay visible as queries. A bounded
run keeps the phase where it stopped and counts both kinds of transitions.

The machine is an operational semantics for the substitution of finite polynomial programs. Its
counters count dispatcher transitions and visible queries. They do not count the code that
implements host-language operations, the size of encoded states, or the machine cost of either.
A cost analysis must bound those separately.

## Main definitions

- `PFunctor.FreeM.HandlerMachine.Phase`: a machine state, either the caller or one active
  handler with the caller's suspended continuation.
- `PFunctor.FreeM.HandlerMachine.Prefix`: the phase where a bounded run stopped, with its two
  transition counters.
- `PFunctor.FreeM.HandlerMachine.runPrefix`: run the machine for at most a given number of
  transitions.
- `PFunctor.FreeM.HandlerMachine.denote`: the program over `Q` that a phase stands for.
- `PFunctor.FreeM.HandlerMachine.Budget`: a sufficient fuel bound derived from the remaining
  caller and handler roll bounds.

## Main statements

- `PFunctor.FreeM.HandlerMachine.runPrefix_resume`: running a prefix and then interpreting the
  phase where it stopped gives the program of the original phase.
- `PFunctor.FreeM.HandlerMachine.runPrefix_transitions`: the counters in each returned prefix
  sum to at most the supplied fuel.
- `PFunctor.FreeM.HandlerMachine.runPrefix_complete`: with `calls * (inner + 2)` fuel, every
  returned prefix contains a caller that has returned, if the caller makes at most `calls`
  calls and every handler makes at most `inner` queries.
- `PFunctor.FreeM.HandlerMachine.map_result_runPrefix`: with that fuel and those bounds, reading
  the result of each returned prefix gives the substituted program with its returns wrapped
  in `some`.
-/

public section

universe u

namespace PFunctor.FreeM.HandlerMachine

open MonadAttach

-- Constructor equations and monadic sequencing share the same polynomial bind operation.
attribute [local implicit_reducible] FreeM.bind

variable {P Q : PFunctor.{u, u}} {α : Type u}

/-- A state of the machine: the caller, or one active handler with the caller's suspended
dependent continuation. -/
inductive Phase (P Q : PFunctor.{u, u}) (α : Type u) where
  /-- The caller runs its program over `P`. -/
  | caller (program : FreeM P α)
  /-- The handler for the call `position` runs its program over `Q`. The caller's continuation
  `next` waits for the answer of type `P.B position`. -/
  | handler (position : P.A) (program : FreeM Q (P.B position))
      (next : P.B position → FreeM P α)

/-- The result of a bounded run: the phase where the run stopped, the number of handler entries
and returns, and the number of queries over `Q` that it executed. -/
structure Prefix (P Q : PFunctor.{u, u}) (α : Type u) where
  /-- Caller or handler code remaining after execution. -/
  phase : Phase P Q α
  /-- Executed handler-entry and handler-return transitions. -/
  administrative : ℕ
  /-- Executed queries against the inner polynomial interface. -/
  queries : ℕ

/-- Charge one administrative transition without changing the visible-query count. -/
@[expose] def Prefix.admin (out : Prefix P Q α) : Prefix P Q α :=
  { out with administrative := out.administrative + 1 }

/-- Charge one actual inner query without changing the administrative count. -/
@[expose] def Prefix.query (out : Prefix P Q α) : Prefix P Q α :=
  { out with queries := out.queries + 1 }

/-- The program over `Q` that a phase stands for, by ordinary dependent handler substitution.
For a handler phase, it runs the handler's program and passes the answer to the substituted
caller continuation. -/
@[expose] def denote (impl : (a : P.A) → FreeM Q (P.B a)) : Phase P Q α → FreeM Q α
  | .caller program => program.liftM impl
  | .handler _ program next => program >>= fun answer => (next answer).liftM impl

/-- Run the machine from `phase` for at most `fuel` transitions. The result is a program over `Q`
that makes the handler queries reached within the fuel and returns the `Prefix` where the run
stopped. A caller that has returned stops the run. Each transition increments one of the two
counters on paths that return a prefix. A query with no answers has no such path. -/
@[expose] def runPrefix (impl : (a : P.A) → FreeM Q (P.B a)) :
    ℕ → Phase P Q α → FreeM Q (Prefix P Q α)
  | 0, phase => pure ⟨phase, 0, 0⟩
  | _ + 1, .caller (.pure value) => pure ⟨.caller (.pure value), 0, 0⟩
  | fuel + 1, .caller (.liftBind a next) =>
      Prefix.admin <$> runPrefix impl fuel (.handler a (impl a) next)
  | fuel + 1, .handler _ (.pure answer) next =>
      Prefix.admin <$> runPrefix impl fuel (.caller (next answer))
  | fuel + 1, .handler a (.liftBind b rest) next =>
      FreeM.liftBind b fun answer =>
        Prefix.query <$> runPrefix impl fuel (.handler a (rest answer) next)

/-- The final result of a phase: the value of a caller that has returned, and `none` for any
other phase. A handler that has returned still needs a transition to pass its answer to the
caller. -/
@[expose] def result : Phase P Q α → Option α
  | .caller (.pure value) => some value
  | _ => none

/-- Running at most `fuel` transitions and then interpreting the phase where the run stopped
gives the program of the original phase. The equality is of programs over `Q`: it keeps the
queries, their adaptive order and the handler's dependent answer type. -/
theorem runPrefix_resume (impl : (a : P.A) → FreeM Q (P.B a))
    (fuel : ℕ) (phase : Phase P Q α) :
    (runPrefix impl fuel phase >>= fun out => denote impl out.phase) = denote impl phase := by
  match fuel, phase with
  | 0, _ => simp [runPrefix]
  | _ + 1, .caller (.pure _) => simp [runPrefix, denote]
  | fuel + 1, .caller (.liftBind a next) =>
      simpa [runPrefix, Prefix.admin, denote] using
        runPrefix_resume impl fuel (.handler a (impl a) next)
  | fuel + 1, .handler _ (.pure answer) next =>
      simpa [runPrefix, Prefix.admin, denote] using
        runPrefix_resume impl fuel (.caller (next answer))
  | fuel + 1, .handler a (.liftBind b rest) next =>
      exact congrArg (FreeM.liftBind b) <| funext fun answer =>
        (bind_map_left Prefix.query _ fun out => denote impl out.phase).trans
          (runPrefix_resume impl fuel (.handler a (rest answer) next))

/-- For every prefix returned by `runPrefix impl fuel phase`, the sum of the administrative
and query counters is at most `fuel`. -/
theorem runPrefix_transitions (impl : (a : P.A) → FreeM Q (P.B a))
    (fuel : ℕ) (phase : Phase P Q α) :
    AllOutputs (fun out => out.administrative + out.queries ≤ fuel)
      (runPrefix impl fuel phase) := by
  match fuel, phase with
  | 0, _ | _ + 1, .caller (.pure _) => simp [runPrefix, allOutputs_pure]
  | fuel + 1, .caller (.liftBind a next) =>
      simpa [runPrefix, Function.comp_def, Prefix.admin, Nat.add_right_comm _ 1] using
        runPrefix_transitions impl fuel (.handler a (impl a) next)
  | fuel + 1, .handler _ (.pure answer) next =>
      simpa [runPrefix, Function.comp_def, Prefix.admin, Nat.add_right_comm _ 1] using
        runPrefix_transitions impl fuel (.caller (next answer))
  | fuel + 1, .handler a (.liftBind b rest) next =>
      rw [runPrefix, allOutputs_liftBind]
      intro answer
      simpa [Function.comp_def, Prefix.query, ← Nat.add_assoc] using
        runPrefix_transitions impl fuel (.handler a (rest answer) next)

/-- A sufficient fuel budget from total roll bounds (`IsTotalRollBound`). For a caller with
bound `n`, the predicate requires `n * (handlerLimit + 2) ≤ fuel`, allowing entry, return and
up to `handlerLimit` queries per call. In a handler phase, it uses a bound `k` for the active
handler and a uniform bound `n` for the caller after any of its answers. It then requires
`n * (handlerLimit + 2) + k + 1 ≤ fuel`, allowing `k` further queries and one return. -/
@[expose] def Budget (handlerLimit : ℕ) : Phase P Q α → ℕ → Prop
  | .caller program, fuel =>
      ∃ n, program.IsTotalRollBound n ∧ n * (handlerLimit + 2) ≤ fuel
  | .handler _ program next, fuel =>
      ∃ n k, program.IsTotalRollBound k ∧ (∀ answer, (next answer).IsTotalRollBound n) ∧
        n * (handlerLimit + 2) + k + 1 ≤ fuel

/-- If every handler makes at most `handlerLimit` queries and `Budget handlerLimit phase fuel`
holds, every prefix returned by `runPrefix impl fuel phase` contains a caller that has
returned. -/
theorem runPrefix_complete_of_budget (impl : (a : P.A) → FreeM Q (P.B a))
    (handlerLimit : ℕ) (himpl : ∀ a, (impl a).IsTotalRollBound handlerLimit)
    (fuel : ℕ) (phase : Phase P Q α) (hbudget : Budget handlerLimit phase fuel) :
    AllOutputs (fun out => ∃ value, out.phase = Phase.caller (FreeM.pure value))
      (runPrefix impl fuel phase) := by
  -- The budget rules out the omitted cases.
  match fuel, phase, hbudget with
  | 0, .caller (.pure _), _ | _ + 1, .caller (.pure _), _ => simp [runPrefix, allOutputs_pure]
  | 0, .caller (.liftBind _ _), ⟨_, ⟨hpos, _⟩, hsize⟩ =>
      exact absurd hsize (Nat.mul_pos hpos (Nat.succ_pos _)).not_ge
  | fuel + 1, .caller (.liftBind a next), ⟨n + 1, ⟨_, hnext⟩, hsize⟩ =>
      rw [runPrefix, allOutputs_map]
      rw [Nat.succ_mul] at hsize
      exact runPrefix_complete_of_budget impl handlerLimit himpl fuel (.handler a (impl a) next)
        ⟨n, handlerLimit, himpl a, hnext, by omega⟩
  | fuel + 1, .handler _ (.pure answer) next, ⟨n, _, _, hnext, hsize⟩ =>
      rw [runPrefix, allOutputs_map]
      exact runPrefix_complete_of_budget impl handlerLimit himpl fuel (.caller (next answer))
        ⟨n, hnext answer, by omega⟩
  | fuel + 1, .handler a (.liftBind b rest) next, ⟨n, k + 1, ⟨_, hrest⟩, hnext, hsize⟩ =>
      rw [runPrefix, allOutputs_liftBind]
      intro answer
      rw [allOutputs_map]
      exact runPrefix_complete_of_budget impl handlerLimit himpl fuel
        (.handler a (rest answer) next) ⟨n, k, hrest answer, hnext, by omega⟩

/-- If the caller makes at most `calls` calls and every handler makes at most `inner` queries,
with `calls * (inner + 2)` fuel every returned prefix contains a caller that has returned. The
fuel includes handler entry and return. -/
theorem runPrefix_complete (impl : (a : P.A) → FreeM Q (P.B a))
    (program : FreeM P α) (calls inner : ℕ)
    (hprogram : program.IsTotalRollBound calls) (himpl : ∀ a, (impl a).IsTotalRollBound inner) :
    AllOutputs (fun out => ∃ value, out.phase = Phase.caller (FreeM.pure value))
      (runPrefix impl (calls * (inner + 2)) (.caller program)) :=
  runPrefix_complete_of_budget impl inner himpl _ _ ⟨calls, hprogram, le_rfl⟩

/-- With the hypotheses and fuel of `runPrefix_complete`, applying `result` to each returned
phase and discarding the counters gives `some <$> program.liftM impl`. This equality of programs
over `Q` preserves the inner queries and their order. -/
theorem map_result_runPrefix (impl : (a : P.A) → FreeM Q (P.B a))
    (program : FreeM P α) (calls inner : ℕ)
    (hprogram : program.IsTotalRollBound calls) (himpl : ∀ a, (impl a).IsTotalRollBound inner) :
    (fun out => result out.phase) <$> runPrefix impl (calls * (inner + 2)) (.caller program) =
      some <$> program.liftM impl := by
  change _ = some <$> denote impl (.caller program)
  rw [← runPrefix_resume impl (calls * (inner + 2)), _root_.map_bind, ← LawfulMonad.bind_pure_comp]
  refine bind_congr_of_canReturn _ fun out hout => ?_
  obtain ⟨value, hvalue⟩ := runPrefix_complete impl program calls inner hprogram himpl out hout
  rw [hvalue]
  rfl

end PFunctor.FreeM.HandlerMachine

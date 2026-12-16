/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Measure.Fork
public import PolyFunTest.PFunctor.FreeCursorStoppingExamples

/-!
# Forks at a stopping rule on a closed program

The fixture is the program of `PolyFunTest/PFunctor/FreeCursorStoppingExamples.lean`: it asks
`target`, then `noise`, then `target` again, and returns the two bits.

The first examples run its forks on a list of bits, one bit for each request. The number of bits
read shows which requests a fork repeats: a fork before call `1` of `target` reads four bits, a
fork before call `0` reads six, and a fork at a rule that never holds reads three. The outputs
show that the second run keeps the answers before the stopping point, and the last component
says whether the two runs take different answers there.

The last example is the bound on the integral for the fork before call `1` of `target`. Every
run makes that call, so the bound holds for every postcondition with values at most one.
-/

@[expose] public section

open PFunctor PFunctor.FreeM MeasureTheory
open scoped ENNReal

namespace PolyFunTest.FreeForkStopping

open PolyFunTest.FreeCursorStopping

/-- Run a program on a list of bits, one for each request. A `noise` request reads its bit as a
tag. The result is `none` when the bits run out. -/
def runBits {β : Type} : List Bool → FreeM Query β → Option β
  | _, .pure x => some x
  | [], .liftBind _ _ => none
  | b :: bits, .liftBind Op.noise next => runBits bits (next (if b then 1 else 0))
  | b :: bits, .liftBind Op.target next => runBits bits (next b)

instance : ∀ a, DecidableEq (Query.B a)
  | .noise => inferInstanceAs (DecidableEq (Fin 2))
  | .target => inferInstanceAs (DecidableEq Bool)

/-- The two outputs of a fork, and whether its runs take different answers where they part. -/
def view (forked : Path.Forked twoTargets) : (Bool × Bool) × (Bool × Bool) × Bool :=
  (output twoTargets forked.fst, output twoTargets forked.snd, decide forked.Diverges)

/-! ## A fork at a fixed rule -/

/-- Before call `1` of `target`: the first bit and the tag are read once, and the second bit is
read twice. -/
example :
    (runBits [true, true, false, true]
        (forkUntil twoTargets (Cursor.atCall Op.target 1))).map view =
      some ((true, false), (true, true), true) := by
  decide +kernel

/-- The same fork with the same answer in both runs does not diverge. -/
example :
    (runBits [true, true, false, false]
        (forkUntil twoTargets (Cursor.atCall Op.target 1))).map view =
      some ((true, false), (true, false), false) := by
  decide +kernel

/-- Three bits are not enough: the second run asks a request of its own. -/
example :
    (runBits [true, true, false]
        (forkUntil twoTargets (Cursor.atCall Op.target 1))).map view = none := by
  decide +kernel

/-- Before call `0` of `target` the whole program is run twice. -/
example :
    (runBits [true, true, false, false, true, true]
        (forkUntil twoTargets (Cursor.atCall Op.target 0))).map view =
      some ((true, false), (false, true), true) := by
  decide +kernel

/-- There is no call `2` of `target`. The run ends before the rule holds, nothing is left to run
twice, and the fork returns the output of the run twice. -/
example :
    (runBits [true, true, false]
        (forkUntil twoTargets (Cursor.atCall Op.target 2))).map view =
      some ((true, false), (true, false), false) := by
  decide +kernel

/-! ## A fork at a rule chosen from the output -/

/-- An output with second bit `true` chooses the call of `target` numbered by its first bit. -/
def choose (x : Bool × Bool) : Option (Fin 2) :=
  if x.2 then some (if x.1 then 1 else 0) else none

/-- The rules to choose from: before call `i` of `target`. -/
def stop (i : Fin 2) (cursor : Cursor twoTargets) : Bool :=
  Cursor.atCall Op.target i cursor

/-- The first run returns `(true, true)` and chooses call `1`. The second run keeps the first bit
and reads one more bit. -/
example :
    (runBits [true, true, true, false] (forkBy twoTargets choose stop)).map
        (Option.map fun r => (r.1, view r.2)) =
      some (some (1, (true, true), (true, false), true)) := by
  decide +kernel

/-- The first run returns `(false, true)` and chooses call `0`. The second run reads three more
bits. -/
example :
    (runBits [false, true, true, true, false, true] (forkBy twoTargets choose stop)).map
        (Option.map fun r => (r.1, view r.2)) =
      some (some (0, (false, true), (true, true), true)) := by
  decide +kernel

/-- The first run returns `(true, false)` and chooses no rule. There is no second run. -/
example :
    (runBits [true, true, false] (forkBy twoTargets choose stop)).map
        (Option.map fun r => (r.1, view r.2)) = some none := by
  decide +kernel

/-- The fork with first run `true`, `1`, `true` and any second answer to call `1` of `target` is a
possible output of the fork at the chosen rule: its first output chooses call `1`, and its first
path is cut before that call. -/
example (second : Bool) :
    some ((1 : Fin 2), (⟨beforeSecond, (⟨true, ⟨⟩⟩ : Path (secondTarget true)),
        (⟨second, ⟨⟩⟩ : Path (secondTarget true))⟩ : Path.Forked twoTargets)) ∈
      MonadAttach.support (forkBy twoTargets choose stop) :=
  (some_mem_support_forkBy_iff twoTargets choose stop 1 _).2
    ⟨by cases second <;> decide +kernel, rfl⟩

/-- A fork whose first output chooses no rule is not a possible output. -/
example (second : Bool) :
    some ((1 : Fin 2), (⟨beforeSecond, (⟨false, ⟨⟩⟩ : Path (secondTarget true)),
        (⟨second, ⟨⟩⟩ : Path (secondTarget true))⟩ : Path.Forked twoTargets)) ∉
      MonadAttach.support (forkBy twoTargets choose stop) :=
  fun h => absurd ((some_mem_support_forkBy_iff twoTargets choose stop 1 _).1 h).1
    (by cases second <;> decide +kernel)

/-! ## The bound on the integral -/

/-- Every path of the fixture stops before call `1` of `target`, so it holds two calls of it. -/
example (p : Path twoTargets) :
    1 < TraceList.occurrences Op.target (Path.trace twoTargets p) :=
  (Path.head?_residual_cut_atCall_ne_none_iff Op.target 1 twoTargets p).1 (by
    obtain ⟨b₁, t, b₂, ⟨⟩⟩ := p
    revert b₁ t b₂
    exact fun (b₁ : Bool) (t : Fin 2) (b₂ : Bool) => by
      revert b₁ t b₂
      decide +kernel)

/-- Every run of the fixture makes call `1` of `target`, and the rule stops only at `target`. So
the bound holds for every postcondition with values at most one, with `c` a bound on the mass of
one answer to `target`. -/
example [∀ a, MeasurableSpace (Query.B a)] [∀ a, DiscreteMeasurableSpace (Query.B a)]
    (ν : (a : Query.A) → Measure (Query.B a)) [∀ a, IsSubprobabilityMeasure (ν a)]
    {S : Bool × Bool → ℝ≥0∞} (hS : ∀ x, S x ≤ 1) {c : ℝ≥0∞} (hc : ∀ b, ν Op.target {b} ≤ c) :
    wpFold (OpSpec.lintegral ν) twoTargets S ^ 2 ≤
      wpFold (OpSpec.lintegral ν) (forkUntil twoTargets (Cursor.atCall Op.target 1))
          (Set.indicator {forked | forked.Diverges} fun forked =>
            S (output twoTargets forked.fst) * S (output twoTargets forked.snd)) +
        c * wpFold (OpSpec.lintegral ν) twoTargets S :=
  sq_wpFold_lintegral_le_forkUntil_diverges_add ν twoTargets _ hS
    (fun cursor hstop a ha b => by
      rw [Cursor.head?_residual_of_atCall hstop] at ha
      cases ha
      exact hc b)
    (by
      rintro ⟨b₁, t, b₂, ⟨⟩⟩ -
      revert b₁ t b₂
      exact fun (b₁ : Bool) (t : Fin 2) (b₂ : Bool) => by
        revert b₁ t b₂
        decide +kernel)

end PolyFunTest.FreeForkStopping

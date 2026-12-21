/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Parallel
public import PolyFun.PFunctor.Free.WP

/-!
# Weakest preconditions of lockstep runs

`PFunctor.FreeM.parallel oa ob` runs two programs in lockstep over the parallel sum `P ∥ Q`. A
call is one-sided while only one program is blocked and joint when both are. This file folds such
runs with a spec of the parallel sum built from a spec `Φ` of `P`, a spec `Ψ` of `Q` and a spec
`J` of the joint calls (`PFunctor.OpSpec.parallel`).

The marginal laws say that the fold of a lockstep run, read through one component, is the fold of
that component's program. `FreeM.wpFold_parallel_fst` needs two hypotheses. The joint spec, read
through the first component, is `Φ`. The second spec keeps constants, because once the first
program has returned, the rest of the run consists of second-side calls whose answers the first
component ignores. `FreeM.wpFold_parallel_snd` is the mirror image.

With integration specs, a joint spec that integrates against a coupling of the two answer
measures satisfies the hypotheses. The measure fold of a lockstep run is then a coupling of the
two measure folds (`PolyFun/PFunctor/Free/Measure/Parallel.lean`).

## Main definitions

* `PFunctor.OpSpec.parallel`: the spec of `P ∥ Q` that specifies left calls by `Φ`, right calls by
  `Ψ` and joint calls by `J`.

## Main statements

* `PFunctor.FreeM.wpFold_parallel_fst`, `PFunctor.FreeM.wpFold_parallel_snd`: the marginal laws.
-/

@[expose] public section

universe uA₁ uA₂ uB uE uF w

namespace PFunctor

variable {P : PFunctor.{uA₁, uB}} {Q : PFunctor.{uA₂, uB}} {l : Type w}

/-- The spec of the parallel sum `P ∥ Q` that specifies a left call by `Φ`, a right call by `Ψ`
and a joint call by `J`. -/
def OpSpec.parallel (Φ : OpSpec P l) (Ψ : OpSpec Q l)
    (J : (a : P.A) → (b : Q.A) → (P.B a × Q.B b → l) → l) : OpSpec (P ∥ Q) l
  | .left a => Φ a
  | .right b => Ψ b
  | .both a b => J a b

namespace FreeM

variable {E : Type uE} {F : Type uF}
variable (Φ : OpSpec P l) (Ψ : OpSpec Q l) (J : (a : P.A) → (b : Q.A) → (P.B a × Q.B b → l) → l)

/-- After the left program returns `x`, the rest of the run read through the first component is
`post x`, when the right spec keeps constants. -/
private theorem wpFold_parallelAfterLeftReturn_fst (hΨ : ∀ (b : Q.A) (t : l), Ψ b (fun _ => t) = t)
    (x : E) (ob : FreeM Q F) (post : E → l) :
    wpFold (Φ.parallel Ψ J) (parallelAfterLeftReturn (P := P) x ob) (fun z => post z.1) =
      post x := by
  induction ob with
  | pure y => rfl
  | lift_bind b next ih =>
    change Ψ b (fun answer => wpFold (Φ.parallel Ψ J) (parallelAfterLeftReturn x (next answer))
      (fun z => post z.1)) = post x
    simp only [ih, hΨ]

/-- After the left program returns `x`, the rest of the run read through the second component is
the fold of the right program. -/
private theorem wpFold_parallelAfterLeftReturn_snd (x : E) (ob : FreeM Q F) (post : F → l) :
    wpFold (Φ.parallel Ψ J) (parallelAfterLeftReturn (P := P) x ob) (fun z => post z.2) =
      wpFold Ψ ob post := by
  induction ob with
  | pure y => rfl
  | lift_bind b next ih =>
    exact congrArg (Ψ b) (funext ih)

/-- **First marginal of a lockstep run.** Suppose that the joint spec read through the first
component is `Φ`, and that the right spec keeps constants. Then the fold of the lockstep run of
`oa` and `ob` read through the first component is the fold of `oa`. -/
theorem wpFold_parallel_fst
    (hJ : ∀ (a : P.A) (b : Q.A) (k : P.B a → l), J a b (fun z => k z.1) = Φ a k)
    (hΨ : ∀ (b : Q.A) (t : l), Ψ b (fun _ => t) = t)
    (oa : FreeM P E) (ob : FreeM Q F) (post : E → l) :
    wpFold (Φ.parallel Ψ J) (parallel oa ob) (fun z => post z.1) = wpFold Φ oa post := by
  induction oa generalizing ob with
  | pure x => exact wpFold_parallelAfterLeftReturn_fst Φ Ψ J hΨ x ob post
  | lift_bind a next ih =>
    cases ob with
    | pure y => exact congrArg (Φ a) (funext fun answer => ih answer (.pure y))
    | liftBind b nextQ =>
      change J a b (fun answer => wpFold (Φ.parallel Ψ J)
        (parallel (next answer.1) (nextQ answer.2)) (fun z => post z.1)) = _
      simp only [ih]
      exact hJ a b fun answer => wpFold Φ (next answer) post

/-- **Second marginal of a lockstep run.** Suppose that the joint spec read through the second
component is `Ψ`, and that the left spec keeps constants. Then the fold of the lockstep run of
`oa` and `ob` read through the second component is the fold of `ob`. -/
theorem wpFold_parallel_snd
    (hJ : ∀ (a : P.A) (b : Q.A) (k : Q.B b → l), J a b (fun z => k z.2) = Ψ b k)
    (hΦ : ∀ (a : P.A) (t : l), Φ a (fun _ => t) = t)
    (oa : FreeM P E) (ob : FreeM Q F) (post : F → l) :
    wpFold (Φ.parallel Ψ J) (parallel oa ob) (fun z => post z.2) = wpFold Ψ ob post := by
  induction oa generalizing ob with
  | pure x => exact wpFold_parallelAfterLeftReturn_snd Φ Ψ J x ob post
  | lift_bind a next ih =>
    cases ob with
    | pure y =>
      change Φ a (fun answer => wpFold (Φ.parallel Ψ J) (parallel (next answer) (.pure y))
        (fun z => post z.2)) = post y
      simp only [ih]
      exact hΦ a (post y)
    | liftBind b nextQ =>
      change J a b (fun answer => wpFold (Φ.parallel Ψ J)
        (parallel (next answer.1) (nextQ answer.2)) (fun z => post z.2)) = _
      simp only [ih]
      exact hJ a b fun answer => wpFold Ψ (nextQ answer) post

end FreeM

end PFunctor

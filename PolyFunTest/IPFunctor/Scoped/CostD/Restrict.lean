/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.Restrict

/-!
# Restricting a term of D to the operations it calls

An effect signature with two operations on words, `true` and `false`, and a loop that calls
`true` on its state. The tests check that its calls are among `{true}` by the Boolean test of its
heads (`Term.headsSubsetB_iff`, which needs the arguments of each constructor of D listed by
`Tm.instFintypeArg`), and that its restriction to `{true}` is the same loop over the smaller
signature (`Tm.restrict_iter` and its siblings).

They fail if the constructors of D stop having a computable list of arguments, or if the
restriction changes the shape of a term.
-/

public section

namespace PolyFunTest.CostDRestrict

open IPFunctor IPFunctor.CostD IPFunctor.ScopedSignature PFunctor

/-- Words, with reversal as the one primitive. -/
abbrev words : Ground.{0} :=
  Ground.ofBase Unit (fun _ => List Bool) (fun _ _ => Unit) fun _ x => x.reverse

/-- Two operations on words. -/
abbrev twoCalls : Effect words := Effect.ofBase Bool (fun _ => ()) (fun _ => ())

/-- The context of a counter and a word. -/
abbrev ctx : List (Ty words.G) := [.nat, .base ()]

/-- `iter n (λ s. query true s) x`. -/
def loop : Tm twoCalls ctx (.base ()) :=
  Tm.iter (Tm.var .zero) (Tm.lam (Tm.query true (Tm.var .zero))) (Tm.var (.succ .zero))

/-- The loop calls only `true`, by the Boolean test of its heads, which needs the arguments of
each constructor of D listed as a `Fintype`. -/
theorem loop_queries : loop.queries ⊆ {true} := by
  have h := (loop.headsSubsetB_iff {h | (headQuery h).all id = true}).1 (by decide)
  intro e he
  simpa [headQuery, queryHead, QueryOp.op] using h he

/-- The restriction is the same loop over the operation `true` alone. -/
example : loop.restrict loop_queries =
    Tm.iter (Tm.var .zero) (Tm.lam (Tm.query (E := twoCalls.restrict {true}) ⟨true, rfl⟩
      (Tm.var .zero))) (Tm.var (.succ .zero)) := by
  have hf := (Tm.queries_arg_subset _ _ 1).trans loop_queries
  have hbody := (Tm.queries_arg_subset _ _ 0).trans hf
  rw [show loop.restrict loop_queries = _ from Tm.restrict_iter _ _ _ loop_queries
    ((Tm.queries_arg_subset _ _ 0).trans loop_queries) hf
    ((Tm.queries_arg_subset _ _ 2).trans loop_queries), Tm.restrict_lam _ hf hbody,
    Tm.restrict_query _ _ hbody ((Tm.queries_arg_subset _ _ 0).trans hbody)]
  rfl

end PolyFunTest.CostDRestrict

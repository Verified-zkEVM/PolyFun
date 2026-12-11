/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.ITree.Resumption
public import PolyFun.PFunctor.M.Vertex

/-!
# Interaction trees as resumptions with an explicit tau event

An interaction tree over `P` has three kinds of node: visible queries, returns and silent steps.
A resumption over `P + y` has the same three kinds, with the event of the `y` summand, which has
one answer, standing for a silent step. The equivalence projects and wraps their shared carrier.
Resumption charge bounds and continuous interpretations apply to interaction trees, with silent
steps counted as calls of `y`.

## Main definitions

* `ITree.toResumptionWithTau`: reads an interaction tree as a resumption over `P + y` whose `y`
  event records silent steps.
* `ITree.ofResumptionWithTau`: reads a resumption over `P + y` as an interaction tree, with the
  `y` event as a silent step.
* `ITree.equivResumptionWithTau`: the exact equivalence between the two.

## Main statements

* `ITree.toResumptionWithTau_bind`: the encoding commutes with `bind`, silent steps included.
* `ITree.toResumptionWithTau_toITree`: on the embedding of a resumption without silent steps, the
  encoding only reindexes the queries into the `P` summand.
-/

@[expose] public section

universe uA uB uα uβ

namespace ITree

variable {P : PFunctor.{uA, uB}} {α : Type uα}

/-- Read the underlying resumption, with the extra unary event recording a silent step. -/
def toResumptionWithTau (tree : _root_.ITree P α) :
    PFunctor.Resumption (P + PFunctor.y.{uA, uB}) α := tree.toM

/-- One-step computational view of the resumption-with-tau encoding. -/
theorem dest_toResumptionWithTau (tree : _root_.ITree P α) :
    PFunctor.Resumption.dest (toResumptionWithTau tree) =
      match ITree.shape' tree with
      | .mk (.pure value) _ => Sum.inl value
      | .mk .step next => Sum.inr
          (.mk (Sum.inr PUnit.unit) fun direction =>
            toResumptionWithTau (next direction))
      | .mk (.query position) next => Sum.inr
          (.mk (Sum.inl position) fun direction =>
            toResumptionWithTau (next direction)) := by
  unfold toResumptionWithTau PFunctor.Resumption.dest
  rw [← ITree.pack_shape' tree]
  rcases hshape : ITree.shape' tree with ⟨shape, next⟩
  cases shape with
  | pure value => rfl
  | step => rfl
  | query position => rfl

@[simp] theorem toResumptionWithTau_pure (value : α) :
    toResumptionWithTau (ITree.pure (F := P) value) =
      PFunctor.Resumption.pure value := rfl

@[simp] theorem toResumptionWithTau_step (tree : _root_.ITree P α) :
    toResumptionWithTau (ITree.step tree) =
      PFunctor.Resumption.query
        (p := P + PFunctor.y.{uA, uB}) (Sum.inr PUnit.unit)
        (fun _ => toResumptionWithTau tree) := rfl

@[simp] theorem toResumptionWithTau_query (position : P.A)
    (next : P.B position → _root_.ITree P α) :
    toResumptionWithTau (ITree.query position next) =
      PFunctor.Resumption.query
        (p := P + PFunctor.y.{uA, uB}) (Sum.inl position)
        (fun direction => toResumptionWithTau (next direction)) := rfl

/-- The exact encoding preserves substitution, including silent steps. -/
@[simp] theorem toResumptionWithTau_bind {β : Type uβ} (tree : _root_.ITree P α)
    (next : α → _root_.ITree P β) :
    toResumptionWithTau (bind tree next) =
      PFunctor.Resumption.bind (toResumptionWithTau tree)
        (fun value => toResumptionWithTau (next value)) := rfl

/-- Encoding the tau-free ITree associated to a resumption agrees with
injecting its visible interface into the resumption-with-tau signature. This is
the commuting square between the tau-free and unrestricted resumption views of
an ITree. -/
theorem toResumptionWithTau_toITree
    (computation : PFunctor.Resumption P α) :
    toResumptionWithTau (PFunctor.Resumption.toITree computation) =
      PFunctor.Resumption.mapLens
        (PFunctor.Lens.inl (P := P) (Q := PFunctor.y.{uA, uB}))
        computation := by
  apply PFunctor.Resumption.bisim
    (fun left right => ∃ source : PFunctor.Resumption P α,
      left = toResumptionWithTau (PFunctor.Resumption.toITree source) ∧
      right = PFunctor.Resumption.mapLens
        (PFunctor.Lens.inl (P := P) (Q := PFunctor.y.{uA, uB})) source)
  · rintro left right ⟨source, rfl, rfl⟩
    rcases hsource : PFunctor.Resumption.dest source with value | ⟨position, next⟩
    · exact .pure value
        (by rw [dest_toResumptionWithTau,
          PFunctor.Resumption.shape'_toITree, hsource])
        (by rw [PFunctor.Resumption.dest_mapLens, hsource])
    · exact .query (Sum.inl position)
        (fun direction => toResumptionWithTau
          (PFunctor.Resumption.toITree (next direction)))
        (fun direction => PFunctor.Resumption.mapLens
          (PFunctor.Lens.inl (P := P) (Q := PFunctor.y.{uA, uB}))
          (next direction))
        (by rw [dest_toResumptionWithTau,
          PFunctor.Resumption.shape'_toITree, hsource])
        (by rw [PFunctor.Resumption.dest_mapLens, hsource]; rfl)
        (fun direction => ⟨next direction, rfl, rfl⟩)
  · exact ⟨computation, rfl, rfl⟩

/-- Decode a resumption over `P + y`, interpreting the `y` event as a silent
ITree step. -/
def ofResumptionWithTau
    (computation : PFunctor.Resumption (P + PFunctor.y.{uA, uB}) α) :
    _root_.ITree P α :=
  ITree.ofM computation

@[simp] theorem ofResumptionWithTau_toResumptionWithTau
    (tree : _root_.ITree P α) :
    ofResumptionWithTau (toResumptionWithTau tree) = tree := rfl

@[simp] theorem toResumptionWithTau_ofResumptionWithTau
    (computation : PFunctor.Resumption (P + PFunctor.y.{uA, uB}) α) :
    toResumptionWithTau (ofResumptionWithTau computation) = computation := rfl

/-- Exact equivalence between interaction trees and resumptions with an
explicit unary tau event. -/
def equivResumptionWithTau :
    _root_.ITree P α ≃
      PFunctor.Resumption (P + PFunctor.y.{uA, uB}) α := equivM

open PFunctor

/-- Encoding silent steps explicitly preserves distinct trees. -/
theorem toResumptionWithTau_injective :
    Function.Injective (toResumptionWithTau (P := P) (α := α)) :=
  toM_injective

@[simp] theorem ofResumptionWithTau_pure (a : α) :
    ofResumptionWithTau (Resumption.pure a : Resumption (P + y.{uA, uB}) α) = pure a := by
  apply toResumptionWithTau_injective
  simp

/-- Decoding a visible query preserves its dependent continuation. -/
theorem ofResumptionWithTau_query (p : P.A) (k : P.B p → Resumption (P + y.{uA, uB}) α) :
    ofResumptionWithTau (Resumption.query (p := P + y.{uA, uB}) (.inl p) k) =
      query p (fun b => ofResumptionWithTau (k b)) := by
  apply toResumptionWithTau_injective
  simp

/-- Decoding a unary administrative event produces one silent step. -/
theorem ofResumptionWithTau_step (k : PUnit.{uB + 1} → Resumption (P + y.{uA, uB}) α) :
    ofResumptionWithTau (Resumption.query (p := P + y.{uA, uB}) (.inr PUnit.unit) k) =
      step (ofResumptionWithTau (k PUnit.unit)) := by
  apply toResumptionWithTau_injective
  simp

/-- The computational view of an explicitly encoded silent-step resumption. -/
theorem shape'_ofResumptionWithTau (t : Resumption (P + y.{uA, uB}) α) :
    shape' (ofResumptionWithTau t) = match Resumption.dest t with
    | .inl a => .mk (.pure a) PEmpty.elim
    | .inr ⟨.inl p, k⟩ => .mk (.query p) (fun b => ofResumptionWithTau (k b))
    | .inr ⟨.inr _, k⟩ => .mk .step (fun b => ofResumptionWithTau (k b)) := by
  rcases ht : Resumption.dest t with a | ⟨p, k⟩
  · have he : t = Resumption.pure a :=
      Resumption.eq_of_dest_eq (ht.trans (Resumption.dest_pure a).symm)
    simp [he, ofResumptionWithTau_pure]
  · have he : t = Resumption.query p k :=
      Resumption.eq_of_dest_eq (ht.trans (Resumption.dest_query p k).symm)
    rcases p with p | tick
    · rw [he, ofResumptionWithTau_query, shape'_query]
    · cases tick
      rw [he, ofResumptionWithTau_step, shape'_step]

end ITree

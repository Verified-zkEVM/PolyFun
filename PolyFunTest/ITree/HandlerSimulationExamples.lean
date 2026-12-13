/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Sim.Facts

/-!
# Universe-polymorphic handler and simulation examples

These examples pin the independent universes of source signatures, target
signatures, returned values, and composed handlers.
-/

@[expose] public section

universe uEA uEB uFA uFB uGA uGB uHA uHB uQA uR

namespace ITree.HandlerSimulationExamples

variable {E : PFunctor.{uEA, uEB}} {F : PFunctor.{uFA, uFB}}
  {G : PFunctor.{uGA, uGB}} {Q : PFunctor.{uQA, uEB}} {R : Type uR}

example (tree : ITree E R) :
    ITree.WeakBisim (ITree.simulate (ITree.Handler.id E) tree) tree :=
  ITree.simulate_id tree

example (handler : ITree.Handler E F) (value : R) :
    ITree.simulate handler (ITree.pure value) = ITree.pure value :=
  ITree.simulate_pure handler value

example (handler : ITree.Handler E F) (event : E.A)
    (cont : E.B event → ITree E R) :
    ITree.simulate handler (ITree.query event cont) =
      ITree.bind (handler event)
        (fun answer => ITree.step (ITree.simulate handler (cont answer))) :=
  ITree.simulate_query_eq_bind handler event cont

example {S : Type uQA} {RR : R → S → Prop}
    (handler : ITree.Handler E F) {tree : ITree E R} {tree' : ITree E S}
    (h : ITree.WeakBisimRel RR tree tree') :
    ITree.WeakBisimRel RR (ITree.simulate handler tree)
      (ITree.simulate handler tree') :=
  ITree.simulate_weakBisimRel handler h

open scoped PFunctor in
example (first : PFunctor.Lens E F) (second : PFunctor.Lens F G)
    (tree : ITree E R) :
    ITree.mapSpec (second ∘ₗ first) tree =
      ITree.mapSpec second (ITree.mapSpec first tree) :=
  ITree.mapSpec_comp first second tree

example {S : Type uQA} (lens : PFunctor.Lens E F)
    (tree : ITree E R) (cont : R → ITree E S) :
    ITree.mapSpec lens (ITree.bind tree cont) =
      ITree.bind (ITree.mapSpec lens tree)
        (fun value => ITree.mapSpec lens (cont value)) :=
  ITree.mapSpec_bind lens tree cont

example {S : Type uQA} (lens : PFunctor.Lens E F)
    (f : R → S) (tree : ITree E R) :
    ITree.mapSpec lens (ITree.map f tree) =
      ITree.map f (ITree.mapSpec lens tree) :=
  ITree.mapSpec_map lens f tree

example {S : Type uQA} (lens : PFunctor.Lens E F)
    (body : S → ITree E (S ⊕ R)) (init : S) :
    ITree.mapSpec lens (ITree.iter body init) =
      ITree.iter (fun s => ITree.mapSpec lens (body s)) init :=
  ITree.mapSpec_iter lens body init

example {S : Type uQA} {T : Type uHA} (lens : PFunctor.Lens E F)
    (first : R → ITree E S) (second : S → ITree E T) (value : R) :
    ITree.mapSpec lens (ITree.cat first second value) =
      ITree.cat (ITree.mapSpec lens ∘ first)
        (ITree.mapSpec lens ∘ second) value :=
  ITree.mapSpec_cat lens first second value

example (first : ITree.Handler E F) (second : ITree.Handler F G)
    (tree : ITree E R) :
    ITree.WeakBisim
      (ITree.simulate second (ITree.simulate first tree))
      (ITree.simulate (second.comp first) tree) :=
  ITree.simulate_comp second first tree

example {H : PFunctor.{uHA, uHB}} (first : ITree.Handler E F)
    (second : ITree.Handler F G) (third : ITree.Handler G H) (a : E.A) :
    ITree.WeakBisim (third.comp (second.comp first) a)
      ((third.comp second).comp first a) :=
  ITree.Handler.comp_assoc_apply third second first a

open scoped PFunctor in
example (first : PFunctor.Lens E F) (second : PFunctor.Lens F G)
    (a : E.A) :
    ITree.WeakBisim
      ((ITree.Handler.ofLens second).comp (ITree.Handler.ofLens first) a)
      (ITree.Handler.ofLens (second ∘ₗ first) a) :=
  ITree.Handler.ofLens_comp_apply first second a

example {H : PFunctor.{uHA, uHB}} (outer : ITree.Handler G H)
    (left : ITree.Handler E G) (right : ITree.Handler Q G) :
    outer.comp (ITree.Handler.case_ left right) =
      ITree.Handler.case_ (outer.comp left) (outer.comp right) :=
  ITree.Handler.comp_case outer left right

end ITree.HandlerSimulationExamples

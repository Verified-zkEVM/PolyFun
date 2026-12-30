/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Substitute
public import PolyFunTest.Realizability.Derivation

/-!
# Substitution checks

On the fixture `polySize` of `PolyFunTest/Realizability/PolyRunClosure.lean`, over its interface
whose positions and answers are natural numbers, the handler `twoStep` answers the request `n` by a
program of two calls: it asks `n`, asks at the answer, and returns the second answer. Under the
answers `allows`, at most the position, it returns at most `n`, so the call `n` that returns `n`
plus its answer keeps its run over the answers of `twoStep` (`IsPolyRealizableOn.mono_allows`).
The implementation family has a polynomial run by `isPolyRealizableOn_call` and
`IsPolyRealizableOn.bindWith`.

With these, both substitution rules build on every input, `Set.univ`:
- `IsPolyRealizableOn.substitute` over the interface itself, with the call `0` after each answer;
- `IsPolyRealizableWithSilentOn.substitute` over the interface beside the silent one, at the silent
  sizes of `PolyFunTest/Realizability/Derivation.lean`, concluding with the substituted program the
  user wrote.

Reading an optional value with a fallback is admissible in `polySize`, as an absent value has size
zero (`StepClass.HasOptionGetD`). These checks fail if a substitution rule gains a hypothesis that
this class cannot meet together with the others, or if a rule stops accepting an implementation that
makes more than one call.

A substitution into the result of the first substitution, which has silent calls, uses
`IsPolyRealizableWithSilentOn.substitute_silent`. `Handler.substFunctor_comp` is checked at
independent position universes.

The last check gives the implementation family a run only on the requests up to `5`. The program
asks `5` and then asks at the answer, so it requests more than `5` only after an answer that
`twoStep` cannot give under `allows`. It fails if the rule asks for the implementation's run on
every request, or for the requests of the program along every answer rather than along the answers
of `twoStep`.
-/

@[expose] public section

namespace PFunctor.SubstituteTest

open CategoryTheory DynSystem DynSystem.DynComputation StepClass PolyRunClosureTest PolyRunLoopTest
  DerivationTest

/-! ## The fixture -/

/-- Reading an optional value with a retained fallback: its size is that of the value, or of the
fallback when the value is absent. -/
instance : polySize.HasOptionGetD where
  getD_mem _ := ⟨1, 1, fun x => le_one_mul_succ_pow_one (by
    rcases x with ⟨_ | value, fallback⟩
    · exact Nat.le_add_left _ _
    · exact Nat.le_add_right _ _)⟩

/-- Answer the request `n` by asking `n`, asking at the answer, and returning the second answer. -/
def twoStep : Handler (FreeM counter) counter where
  toFun position := FreeM.lift position >>= fun direction => FreeM.lift direction

/-- Under `allows`, the answers of `twoStep` at `n` are at most `n`. -/
theorem answersUnder_twoStep (position : counter.A) (direction : counter.B position)
    (h : twoStep.answersUnder allows position direction) : allows position direction :=
  (FreeM.leavesSatisfyUnder_iff_forall_reachable allows (twoStep position) (· ≤ position)).1
    (fun _ hfirst _ hsecond => le_trans hsecond hfirst) direction
    ((Handler.answersUnder_iff _ _ _ _).1 h)

/-- An answer index of the counter interface has as size the sum of its parts. -/
abbrev idxSize : polySize.Str counter.Idx := fun index => index.1 + index.2

/-- The first answer, read from the request and its answer index. -/
theorem hfirst : polySize.Hom (HasProd.prod (bdOf id id).input (bdOf id id).idx) (bdOf id id).out
    fun x : ℕ × counter.Idx => x.2.2 :=
  ⟨1, 1, fun x => le_one_mul_succ_pow_one (by
    change x.2.2 ≤ x.1 + (x.2.1 + x.2.2)
    exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _))⟩

/-- The second request is the first answer. -/
theorem hquerySecond : polySize.Hom ((bdOf id id).strongMid idxSize).input id
    fun x : ℕ × ℕ => (x.1 : counter.A) :=
  ⟨1, 1, fun x => le_one_mul_succ_pow_one (Nat.le_add_right x.1 x.2)⟩

/-- The second answer, as an answer index at the original request. -/
theorem hsecond : polySize.Hom (HasProd.prod ((bdOf id id).strongMid idxSize).input idxSize)
    idxSize fun x : (ℕ × ℕ) × counter.Idx => (⟨x.1.2, x.2.2⟩ : counter.Idx) :=
  ⟨1, 1, fun x => le_one_mul_succ_pow_one (by
    change x.1.2 + x.2.2 ≤ (x.1.1 + x.1.2) + (x.2.1 + x.2.2)
    omega)⟩

/-- The implementation family of `twoStep`, which returns the answer index at each request, has a
polynomial run on every request. -/
theorem himpl : IsPolyRealizableOn polySize (bd.implementation bd.pos bd.idx) allows Set.univ
    fun position => (fun direction => (⟨position, direction⟩ : counter.Idx)) <$>
      twoStep position :=
  ((isPolyRealizableOn_call (bd := bdOf id id) (query := id) (polySize.id_mem _) hfirst
    (htagOf _ _) ⟨id, isPolyBounded_size _, fun _ _ _ h => h⟩).bindWith
    (next := fun position first => FreeM.lift (P := counter) first >>= fun second =>
      pure (⟨position, second⟩ : counter.Idx))
    (isPolyRealizableOn_call (bd := (bdOf id id).strongMid idxSize) hquerySecond hsecond
      (htagOf (HasProd.prod id id) idxSize)
      ⟨fun x => x.1 + x.2, isPolyBounded_size _, fun x _ direction h =>
        (Nat.add_le_add_left (h : direction ≤ x.1) x.2).trans (Nat.add_comm _ _).le⟩)).congr
    fun _ => rfl

/-- The call `n` that returns `n` plus its answer, over the answers of `twoStep`. -/
theorem hprogram : IsPolyRealizableOn polySize bd (twoStep.answersUnder allows) Set.univ fun n =>
    FreeM.lift (P := counter) n >>= fun direction => pure (n + direction) :=
  (isPolyRealizableOn_call hquery hanswer htag out_le).mono_allows answersUnder_twoStep

/-! ## The substitution rules -/

/-- Substituting `twoStep` over the interface itself, with the call `0` after each answer. -/
example : IsPolyRealizableOn polySize (bd.withInterface bd.pos bd.idx) allows Set.univ fun n =>
    (FreeM.lift (P := counter) n >>= fun direction => pure (n + direction)).liftM
      (twoStep.thenTick 0) :=
  IsPolyRealizableOn.substitute hprogram himpl (fun _ _ => FreeM.callsIn_univ _)
    (fun _ => hzero _) htag

/-- Substituting `twoStep` over the interface beside the silent one, with the silent call after
each answer. The conclusion names the substituted program. -/
example : IsPolyRealizableWithSilentOn polySize (bd.withInterface silentPos silentIdx) allows
    Set.univ fun n =>
      (FreeM.lift (P := counter) n >>= fun direction => pure (n + direction)).liftM twoStep :=
  IsPolyRealizableWithSilentOn.substitute hprogram himpl (fun _ _ => FreeM.callsIn_univ _)
    (hinl _ _) (fun _ => ⟨0, 0, fun _ => Nat.zero_le _⟩) (htagSilent _ _)

/-! ## Chained substitution

`IsPolyRealizableWithSilentOn.substitute` gives the substituted program a derivation with silent
calls, so its own rule cannot substitute into that program again. The check below substitutes
`twoStep` into the result of the first substitution with
`IsPolyRealizableWithSilentOn.substitute_silent`. It fails if that rule asks for a derivation of
the outer program without silent calls, or if it gains a hypothesis that `polySize` cannot meet at
the silent sizes. The silent position has size zero, so the case split on the positions of
`counter + y` is the identity of `silentPos` (`hpos`).
-/

/-- The first substitution, over the answers of `twoStep`. -/
theorem substituted : IsPolyRealizableWithSilentOn polySize (bd.withInterface silentPos silentIdx)
    (twoStep.answersUnder allows) Set.univ fun n =>
      (FreeM.lift (P := counter) n >>= fun direction => pure (n + direction)).liftM twoStep :=
  (IsPolyRealizableWithSilentOn.substitute hprogram himpl (fun _ _ => FreeM.callsIn_univ _)
    (hinl _ _) (fun _ => ⟨0, 0, fun _ => Nat.zero_le _⟩) (htagSilent _ _)).mono_allows
    answersUnder_twoStep

/-- The positions of `counter + y` split into those of `counter` and the silent one. -/
theorem hpos : polySize.Hom silentPos (HasSum.sum bd.pos fun _ => 0)
    fun position : (counter + y.{0, 0}).A => (position : ℕ ⊕ PUnit) :=
  polySize.id_mem silentPos

/-- An answer index of `counter` keeps its size at the silent sizes. -/
theorem hidx : polySize.Hom bd.idx silentIdx
    fun index : counter.Idx => (⟨.inl index.1, index.2⟩ : (counter + y.{0, 0}).Idx) :=
  polySize.id_mem bd.idx

/-- The silent answer index has size zero. -/
theorem hsilent : polySize.Hom (fun _ => 0) silentIdx
    fun position : y.{0, 0}.A => (⟨.inr position, PUnit.unit⟩ : (counter + y.{0, 0}).Idx) :=
  ⟨0, 0, fun _ => Nat.zero_le _⟩

/-- Substituting `twoStep` again, into a program whose derivation makes silent calls. -/
example : IsPolyRealizableWithSilentOn polySize (bd.withInterface silentPos silentIdx) allows
    Set.univ fun n =>
      ((FreeM.lift (P := counter) n >>= fun direction => pure (n + direction)).liftM
        twoStep).liftM twoStep :=
  substituted.substitute_silent himpl (fun _ _ => FreeM.callsIn_univ _) hpos hidx hsilent
    (hinl _ _) (fun _ => ⟨0, 0, fun _ => Nat.zero_le _⟩) (htagSilent _ _)

/-! ## Substitution as a functor

These checks fail if `Handler.substFunctor_comp` composes the functors in the other order, or ties
the position universes of the three interfaces together. The interfaces differ, so only one order
of `⋙` typechecks.
-/

/-- Substituting a composite of free handlers is substituting the first, then the second. -/
example {p : PFunctor.{2, 0}} {q : PFunctor.{3, 0}} {r : PFunctor.{1, 0}}
    (first : Handler (FreeM q) p) (second : Handler (FreeM r) q) :
    Handler.substFunctor (second.comp first) =
      Handler.substFunctor first ⋙ Handler.substFunctor second :=
  Handler.substFunctor_comp second first

/-! ## Universes

These checks fail if the handler-level declarations tie the universes of the handled interface to
those of the target interface beyond what `FreeM.liftM` needs.
-/

/-- A free handler and its target interface may live in unrelated universes. -/
example {p : PFunctor.{2, 1}} {r : PFunctor.{3, 0}} (impl : Handler (FreeM r) p) (tick : r.A)
    (allows : ∀ position, r.B position → Prop) : ∀ position, p.B position → Prop :=
  (impl.thenTick tick).answersUnder allows

/-- Erasure after the silent call needs only the answer universes to agree. -/
example {p : PFunctor.{2, 1}} {r : PFunctor.{3, 1}} (impl : Handler (FreeM r) p) :
    (Handler.eraseSilent r).comp
      ((impl.mapTarget fun x => x.mapLens (Lens.inl (Q := y.{3, 1}))).thenTick (.inr PUnit.unit)) =
        impl :=
  Handler.eraseSilent_comp_thenTick impl

/-! ## A domain of requests -/

/-- Ask `5`, then ask at the answer. -/
def askFive : ℕ → FreeM counter ℕ := fun _ =>
  FreeM.lift (P := counter) 5 >>= fun first => FreeM.lift (P := counter) first

/-- The program `askFive` has a polynomial run over the answers of `twoStep`. -/
theorem askFive_isPolyRealizableOn :
    IsPolyRealizableOn polySize bd (twoStep.answersUnder allows) Set.univ askFive :=
  (((isPolyRealizableOn_call (bd := bdOf id id) (query := fun _ => (5 : ℕ))
      (isPolyBounded_const (C := sizes) id 5) (hanswerDirection id) (htagOf _ _)
      ⟨fun _ => 5, isPolyBounded_const _ 5, fun _ _ _ h => h⟩).bindWith (outRep := id)
    (next := fun _ first => FreeM.lift (P := counter) first >>= fun second => pure second)
    (isPolyRealizableOn_call (bd := (bdOf id id).strongMid id) (query := fun x => x.1)
      ⟨1, 1, fun x => le_one_mul_succ_pow_one (Nat.le_add_right x.1 x.2)⟩
      (hanswerDirection (HasProd.prod id id)) (htagOf (HasProd.prod id id) id)
      ⟨fun x => x.1 + x.2, isPolyBounded_size _, fun x _ direction h =>
        (h : direction ≤ x.1).trans (Nat.le_add_right _ _)⟩)).congr fun _ => by
    simp only [askFive, bind_pure]).mono_allows answersUnder_twoStep

/-- Along the answers of `twoStep`, `askFive` requests only numbers up to `5`. -/
theorem askFive_callsIn (input : ℕ) :
    ((askFive input).restrict (twoStep.answersUnder allows)).CallsIn (Set.Iic 5 : Set ℕ) :=
  (FreeM.callsIn_liftBind_iff _ _).2 ⟨le_refl 5, fun first => (FreeM.callsIn_liftBind_iff _ _).2
    ⟨answersUnder_twoStep 5 first.val first.property, fun _ => FreeM.callsIn_pure _⟩⟩

/-- The implementation family of `twoStep`, on the requests up to `5`. -/
theorem himplIic : IsPolyRealizableOn polySize (bd.implementation bd.pos bd.idx) allows
    (Set.Iic 5 : Set ℕ) fun position =>
      (fun direction => (⟨position, direction⟩ : counter.Idx)) <$> twoStep position :=
  himpl.mono (Set.subset_univ _)

/-- Substituting `twoStep` into `askFive` needs the implementation's run only up to `5`. -/
example : IsPolyRealizableOn polySize (bd.withInterface bd.pos bd.idx) allows Set.univ fun n =>
    (askFive n).liftM (twoStep.thenTick 0) :=
  IsPolyRealizableOn.substitute askFive_isPolyRealizableOn himplIic
    (fun input _ => askFive_callsIn input) (fun _ => hzero _) htag

end PFunctor.SubstituteTest

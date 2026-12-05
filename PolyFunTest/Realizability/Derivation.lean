/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Silent
public import PolyFunTest.Realizability.Loop

/-!
# Derivation checks

On the fixture `polySize` of `PolyFunTest/Realizability/PolyRunClosure.lean`, over its interface
whose positions and answers are natural numbers:
- the program that calls `n`, calls at the result `v` and returns `n` plus the second answer, then
  squares the result, has a polynomial run by `isPolyRealizableBy_call`,
  `IsPolyRealizableBy.bindWith` and `IsPolyRealizableBy.mapResult`, stated on the program in `do`
  notation. With no answer allowed, the first call keeps its run (`IsPolyRealizableBy.antitone`);
- the search over the input list for the first element whose call has a nonzero answer, with no
  call between iterations, has a polynomial run with silent calls by
  `IsPolyRealizableWithSilent.findSomeM?`. Its step reads the element from the loop state by
  `IsPolyRealizableBy.precomp` and comes from a polynomial run over the interface along `Lens.inl`
  (`IsPolyRealizableWithSilent.of_isPolyRealizableBy`). The positions of `counter + y` have as
  size their number, or zero at the silent position. The answer indices have as size the sum of
  the position and the answer, or zero at the silent one.

These checks fail if a rule stops unifying with the binds of a program in `do` notation, if a rule
gains a hypothesis that this class cannot meet together with the others, or if the search rule
comes to need a call between iterations in the program.
-/

@[expose] public section

namespace PFunctor.DerivationTest

open DynSystem DynSystem.DynComputation StepClass PolyRunClosureTest PolyRunLoopTest

/-! ## Binds and calls -/

/-- The bound on the results of the first call. -/
theorem out_le : ∃ bound : ℕ → ℕ, IsPolyBounded bd.input bound ∧
    ∀ input direction, allows (id input) direction →
      HasSize.size bd.out (input + direction) ≤ bound input :=
  PolyRun.exists_size_answer_le_of_size_idx_le hanswer idx_le

/-- The second call's result `n + b` is at most the size `v + n` of its input. -/
theorem out_le₂ : ∃ bound : ℕ × ℕ → ℕ, IsPolyBounded (bd.strongMid bd.out).input bound ∧
    ∀ input direction, allows input.1 direction →
      HasSize.size (bd.strongMid bd.out).out (input.2 + direction) ≤ bound input :=
  ⟨fun x => x.1 + x.2, isPolyBounded_size _,
    fun x _ hallows => (Nat.add_le_add_left hallows x.2).trans (Nat.add_comm x.2 x.1).le⟩

/-- Call `n`, call at the result, and square `n` plus the second answer. -/
example : IsPolyRealizableBy polySize (bd.withOut bd.out) allows fun n =>
    (fun m => m * m) <$> do
      let v ← FreeM.lift (P := counter) n >>= fun direction => pure (n + direction)
      let direction ← FreeM.lift (P := counter) v
      return n + direction :=
  ((isPolyRealizableBy_call hquery hanswer htag out_le).bindWith
    (isPolyRealizableBy_call hquery₂ hanswer₂ htag₂ out_le₂)).mapResult hsquare

/-- With no answer allowed, the first call keeps its polynomial run. -/
example : IsPolyRealizableBy polySize bd (fun _ _ => False) fun n =>
    FreeM.lift (P := counter) n >>= fun direction => pure (n + direction) :=
  (isPolyRealizableBy_call hquery hanswer htag out_le).antitone fun _ _ h => h.elim

/-! ## A search with no calls between iterations -/

/-- A position of `counter + y` has as size its number, and the silent position has size zero. -/
def silentPos : polySize.Str (counter + y.{0, 0}).A := Sum.elim id fun _ => 0

/-- An answer index of `counter + y` has as size the sum of its parts, and the silent one has size
zero. -/
def silentIdx : polySize.Str (counter + y.{0, 0}).Idx
  | ⟨.inl position, direction⟩ => Nat.add position direction
  | ⟨.inr _, _⟩ => 0

/-- The search returns optional numbers, with the silent encodings. -/
abbrev bdSilent : DynComputation.Boundary polySize (counter + y.{0, 0}) (List ℕ) ℕ :=
  ⟨listSize, id, silentPos, silentIdx⟩

/-- `Lens.inl` from the counter interface is admissible at the silent sizes. -/
theorem hinl {α β : Type} (inputRep : polySize.Str α) (outRep : polySize.Str β) :
    (Lens.inl (P := counter) (Q := y.{0, 0})).IsAdmissible polySize (bdOf inputRep outRep)
      silentPos silentIdx where
  onPos := ⟨1, 1, fun position => le_one_mul_succ_pow_one le_rfl⟩
  onPull := ⟨1, 1, by
    rintro ⟨value | exposed, ⟨_ | _, direction⟩⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · rename_i position
      beta_reduce
      by_cases h : position = exposed
      · subst h
        rw [show Lens.inl.pullHeadIdx β (Sum.inr position, ⟨Sum.inl position, direction⟩) =
          some ⟨position, direction⟩ from Lens.inl.pullHeadIdx_inr_toFunA β position direction]
        exact le_one_mul_succ_pow_one (Nat.le_add_left _ _)
      · rw [show Lens.inl.pullHeadIdx β (Sum.inr exposed, ⟨Sum.inl position, direction⟩) = none
          from Lens.inl.pullHeadIdx_inr_of_ne β exposed fun h' => h (Sum.inl_injective h')]
        exact Nat.zero_le _
    · rename_i position
      beta_reduce
      rw [show Lens.inl.pullHeadIdx β (Sum.inr exposed, ⟨Sum.inr position, direction⟩) = none
        from Lens.inl.pullHeadIdx_inr_of_ne β exposed Sum.inr_ne_inl]
      exact Nat.zero_le _⟩

/-- The tag test of `counter + y` at the silent sizes. -/
theorem htagSilent {α β : Type} (inputRep : polySize.Str α) (outRep : polySize.Str β) :
    (Lens.id (counter + y.{0, 0})).IsAdmissible polySize
      (⟨inputRep, outRep, silentPos, silentIdx⟩ :
        DynComputation.Boundary polySize (counter + y.{0, 0}) α β) silentPos silentIdx where
  onPos := polySize.id_mem _
  onPull := ⟨1, 1, by
    rintro ⟨value | exposed, index⟩
    · exact Nat.zero_le _
    · change HasOption.option silentIdx
        ((Lens.id (counter + y.{0, 0})).pullHeadIdx β (Sum.inr exposed, index)) ≤ _
      by_cases h : index.1 = exposed
      · subst h
        rw [show (Lens.id (counter + y.{0, 0})).pullHeadIdx β (Sum.inr index.1, index) =
          some index from (Lens.id _).pullHeadIdx_inr_toFunA β index.1 index.2]
        exact le_one_mul_succ_pow_one (Nat.le_add_left _ _)
      · rw [Lens.pullHeadIdx_inr_of_ne _ _ _ h]
        exact Nat.zero_le _⟩

/-- The search over the input list for the first element whose call has a nonzero answer, with no
call between iterations, has a polynomial run with silent calls. -/
example : IsPolyRealizableWithSilent polySize (bdSilent.withOut (HasOption.option id)) allows
    fun list => list.findSomeM? fun head => do
      let direction ← FreeM.lift (P := counter) head
      return if direction = 0 then none else some direction := by
  refine IsPolyRealizableWithSilent.findSomeM? (bd := bdSilent) (list := id) listRep hfound ?_
    (isPolyBounded_const (C := sizes) _ 0) (htagSilent _ _) (polySize.id_mem _)
  exact IsPolyRealizableWithSilent.of_isPolyRealizableBy
    (IsPolyRealizableBy.precomp ⟨findStepRun, implements_findStepRun⟩
      (HasProd.snd_mem (C := polySize) listSize id)) (hinl _ _)

end PFunctor.DerivationTest

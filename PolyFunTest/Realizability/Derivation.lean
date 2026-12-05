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
whose positions and answers are natural numbers, each program has a polynomial run on every input,
`Set.univ`:
- the program that calls `n`, calls at the result `v` and returns `n` plus the second answer, then
  squares the result, has a polynomial run by `isPolyRealizableOn_call`,
  `IsPolyRealizableOn.bindWith` and `IsPolyRealizableOn.mapResult`, stated on the program in `do`
  notation. The second call is derived on the domain that `bindWith` asks for, the pairs of an
  input and an answer the first call can return. Restricting the allowed answers keeps the run
  (`IsPolyRealizableOn.mono_allows`);
- the call `n` that returns `n` plus the answer, with the result multiplied by `n`, has a
  polynomial run by `IsPolyRealizableOn.mapWith`, whose map reads the input and the value. It has
  one with silent calls by `IsPolyRealizableWithSilentOn.mapWith`, after the call is brought in
  along `Lens.inl`. Both are stated on an arbitrary domain `s`;
- the call `n` whose only allowed answer is `0`, followed by `n` doublings of the answer, has a
  polynomial run by `IsPolyRealizableOn.bindWith` and `IsPolyRealizableOn.iterate_of_le_size`.
  The loop's invariant, that the value is `0`, holds at the start only on the domain that
  `bindWith` asks for;
- the search over the input list for the first element whose call has a nonzero answer, with no
  call between iterations, has a polynomial run with silent calls by
  `IsPolyRealizableWithSilentOn.findSomeM?`. Its step reads the element from the loop state by
  `IsPolyRealizableOn.precomp` and comes from a polynomial run over the interface along `Lens.inl`
  (`IsPolyRealizableWithSilentOn.of_isPolyRealizableOn`). The positions of `counter + y` have as
  size their number, or zero at the silent position. The answer indices have as size the sum of
  the position and the answer, or zero at the silent one;
- the call whose only allowed answer is `0`, followed by doublings with no call between them, has
  a polynomial run with silent calls by `IsPolyRealizableWithSilentOn.bindWith` and
  `IsPolyRealizableWithSilentOn.iterate_of_le_size`, with the loop on the domain read off the
  program as written;
- the call `n`, answered by some `b ≤ n` and returning `n + b`, has a polynomial run with silent
  calls by `isPolyRealizableWithSilentOn_call`, with no lens: the call is tagged by `Sum.inl`, and
  the answer map reads an answer index of `counter + y`, with `0` at the silent answer.

These checks fail if a rule stops unifying with the binds of a program in `do` notation, or if a
rule gains a hypothesis that this class cannot meet together with the others. They also fail if
either `bindWith` asks for its continuation at every pair of a value and an input, or if the search
rule comes to need a call between iterations in the program, or if the call rule with silent calls
comes to need a lens or stops unifying with a call written with `>>=`. The `mapWith` checks fail if
either rule stops inferring its map from a program in `<$>` form, if its map stops reading the
input, or if it stops holding on every domain.
-/

@[expose] public section

namespace PFunctor.DerivationTest

open DynSystem DynSystem.DynComputation StepClass PolyRunClosureTest PolyRunLoopTest

/-! ## Binds and calls -/

/-- The bound on the results of the first call, on every domain. -/
theorem out_le {s : Set ℕ} : ∃ bound : ℕ → ℕ, IsPolyBounded bd.input bound ∧
    ∀ input ∈ s, ∀ direction, allows (id input) direction →
      HasSize.size bd.out (input + direction) ≤ bound input :=
  PolyRun.exists_size_answer_le_of_size_idx_le hanswer idx_le

/-- The second call's result `n + b` is at most the size `v + n` of its input, on every domain. -/
theorem out_le₂ {s : Set (ℕ × ℕ)} :
    ∃ bound : ℕ × ℕ → ℕ, IsPolyBounded (bd.strongMid bd.out).input bound ∧
      ∀ input ∈ s, ∀ direction, allows input.1 direction →
        HasSize.size (bd.strongMid bd.out).out (input.2 + direction) ≤ bound input :=
  ⟨fun x => x.1 + x.2, isPolyBounded_size _,
    fun x _ _ hallows => (Nat.add_le_add_left hallows x.2).trans (Nat.add_comm x.2 x.1).le⟩

/-- Call `n`, call at the result, and square `n` plus the second answer. -/
example : IsPolyRealizableOn polySize (bd.withOut bd.out) allows Set.univ fun n =>
    (fun m => m * m) <$> do
      let v ← FreeM.lift (P := counter) n >>= fun direction => pure (n + direction)
      let direction ← FreeM.lift (P := counter) v
      return n + direction :=
  ((isPolyRealizableOn_call hquery hanswer htag out_le).bindWith
    (isPolyRealizableOn_call hquery₂ hanswer₂ htag₂ out_le₂)).mapResult hsquare

/-- With no answer allowed, the first call keeps its polynomial run. -/
example : IsPolyRealizableOn polySize bd (fun _ _ => False) Set.univ fun n =>
    FreeM.lift (P := counter) n >>= fun direction => pure (n + direction) :=
  (isPolyRealizableOn_call hquery hanswer htag out_le).mono_allows fun _ _ h => h.elim

/-! ## A map of the result that reads the input -/

/-- Multiplying the value by the input, on the pair `(input, value)`. -/
theorem hmul : polySize.Hom (HasProd.prod bd.input bd.out) bd.out fun x : ℕ × ℕ => x.1 * x.2 :=
  ⟨1, 2, fun x => by
    change x.1 * x.2 ≤ 1 * (x.1 + x.2 + 1) ^ 2
    rw [one_mul, Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)⟩

/-- Call `n` and multiply `n` plus the answer by `n`, on every domain. The map reads the input,
which `IsPolyRealizableOn.mapResult` cannot. -/
example {s : Set ℕ} : IsPolyRealizableOn polySize (bd.withOut bd.out) allows s fun n =>
    (n * ·) <$> (FreeM.lift (P := counter) n >>= fun direction => pure (n + direction)) :=
  (isPolyRealizableOn_call hquery hanswer htag out_le).mapWith hmul

/-! ## A precondition from the first part of a bind -/

/-- The call `n` may be answered only by `0`. -/
def allowsZero : ∀ position, counter.B position → Prop := fun _ direction => direction = 0

/-- Doubling the value, on the loop's input paired with the value. -/
theorem hdouble :
    polySize.Hom (HasProd.prod (bd.strongMid bd.out).input (bd.strongMid bd.out).out)
      (bd.strongMid bd.out).out fun x : (ℕ × ℕ) × ℕ => 2 * x.2 :=
  ⟨2, 1, fun x => by
    change 2 * x.2 ≤ 2 * (x.1.1 + x.1.2 + x.2 + 1) ^ 1
    rw [pow_one]
    omega⟩

/-- The call `n`, whose only allowed answer is `0`, then `n` doublings of the answer, with the call
`0` after each doubling, has a polynomial run on every input.

The rule `IsPolyRealizableOn.bindWith` asks for the loop only on the pairs `(y, n)` such that the
call `n` can return `y` under `allowsZero`, which forces `y = 0`. On that domain the loop of
`IsPolyRealizableOn.iterate` keeps the invariant that the value is `0`, so its values have size `0`.
The invariant holds at the start, `init (y, n) = y`, only on that domain.

A bind rule without a precondition would ask for the loop on `Set.univ`, every pair of a value and
an input. At a pair with a nonzero value the invariant fails at the start, and a run would also
have to bound large returns. Every call of the loop is to `0`, whose answer `0` is allowed, so from
the pair `(1, n)` the loop returns `2 ^ n` along allowed answers. `PolyRun.exists_result_le` bounds
every value that a run returns at a state it reaches by a polynomial in the size `n + 1` of the
pair. This file does not prove that no run on `Set.univ` exists. That needs a converse of
`DynComputation.Implements.post_of_reachableUnder`, from a return of the program to a state that
the machine reaches, and a comparison of `2 ^ n` with every polynomial in `n`. -/
example : IsPolyRealizableOn polySize (bd.withOut bd.out) allowsZero Set.univ fun n =>
    (FreeM.lift (P := counter) n >>= fun direction => pure direction) >>= fun y =>
      Nat.iterateM n (fun value => do
        let value' ← pure (2 * value)
        FreeM.lift (P := counter) 0 >>= fun _ => pure value') y := by
  refine (isPolyRealizableOn_call hquery hsnd htag
    ⟨fun _ => 0, isPolyBounded_const _ 0, fun _ _ _ h => h.le⟩).bindWith ?_
  refine IsPolyRealizableOn.iterate_of_le_size (step := fun x => pure (2 * x.2)) natRep
    (fun _ => le_rfl) (isPolyRealizableOn_ofFn hdouble) (hzero _) htag₂
    (HasProd.snd_mem (C := polySize) id id) (HasProd.fst_mem (C := polySize) id id)
    (fun _ value _ => value = 0) ?_ (fun _ _ _ _ _ _ => Set.mem_univ _) ?_
    ⟨fun _ => 0, isPolyBounded_const _ 0, fun _ _ _ _ _ h => h.le⟩
  · rintro ⟨y, n⟩ ⟨_, hy⟩
    refine (FreeM.leavesSatisfyUnder_iff_forall_reachable _ _ (· = 0)).1 ?_ y hy
    exact fun _ h => h
  · rintro _ _ _ _ _ rfl
    rfl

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
example : IsPolyRealizableWithSilentOn polySize (bdSilent.withOut (HasOption.option id)) allows
    Set.univ fun list => list.findSomeM? fun head => do
      let direction ← FreeM.lift (P := counter) head
      return if direction = 0 then none else some direction := by
  refine IsPolyRealizableWithSilentOn.findSomeM? (bd := bdSilent) (list := id) (t := Set.univ)
    listRep hfound ?_ (isPolyBounded_const (C := sizes) _ 0) (htagSilent _ _) (polySize.id_mem _)
    fun _ _ _ _ => trivial
  exact IsPolyRealizableWithSilentOn.of_isPolyRealizableOn
    (IsPolyRealizableOn.precomp ⟨findStepRun, implements_findStepRun⟩
      (HasProd.snd_mem (C := polySize) listSize id)) (hinl _ _)

/-! ## A precondition from the first part of a bind, with silent calls -/

/-- The doubling loop of the check above as a user writes it, with no call between iterations: the
call `n`, whose only allowed answer is `0`, then `n` doublings of the answer. It has a polynomial
run with silent calls by `IsPolyRealizableWithSilentOn.bindWith` and
`IsPolyRealizableWithSilentOn.iterate_of_le_size`. The domain of the loop is read off the program
as written, the pairs `(y, n)` such that the call `n` can return `y` under `allowsZero`, and the
invariant that the value is `0` holds at the start only there. -/
example : IsPolyRealizableWithSilentOn polySize
    ((bd.withInterface silentPos silentIdx).withOut bd.out) allowsZero Set.univ fun n =>
      (FreeM.lift (P := counter) n >>= fun direction => pure direction) >>= fun y =>
        Nat.iterateM n (fun value => pure (2 * value)) y := by
  refine (IsPolyRealizableWithSilentOn.of_isPolyRealizableOn (isPolyRealizableOn_call hquery hsnd
    htag ⟨fun _ => 0, isPolyBounded_const _ 0, fun _ _ _ h => h.le⟩) (hinl id id)).bindWith ?_
  refine IsPolyRealizableWithSilentOn.iterate_of_le_size
    (bd := (bd.withInterface silentPos silentIdx).strongMid bd.out)
    (step := fun _ value => pure (2 * value)) natRep (fun _ => le_rfl)
    (isPolyRealizableWithSilentOn_ofFn hdouble) (isPolyBounded_const (C := sizes) _ 0)
    (htagSilent _ _) (HasProd.snd_mem (C := polySize) id id)
    (HasProd.fst_mem (C := polySize) id id) (fun _ value _ => value = 0) ?_
    (fun _ _ _ _ _ _ => Set.mem_univ _) ?_
    ⟨fun _ => 0, isPolyBounded_const _ 0, fun _ _ _ _ _ h => h.le⟩
  · rintro ⟨y, n⟩ ⟨_, hy⟩
    refine (FreeM.leavesSatisfyUnder_iff_forall_reachable _ _ (· = 0)).1 ?_ y hy
    exact fun _ h => h
  · rintro _ _ _ _ _ rfl
    rfl

/-! ## A map of the result that reads the input, with silent calls -/

/-- The map of the result that reads the input, with silent calls, on every domain: the call
brought in along `Lens.inl`, then `IsPolyRealizableWithSilentOn.mapWith`. -/
example {s : Set ℕ} : IsPolyRealizableWithSilentOn polySize
    ((bd.withInterface silentPos silentIdx).withOut bd.out) allows s fun n =>
      (n * ·) <$> (FreeM.lift (P := counter) n >>= fun direction => pure (n + direction)) :=
  (IsPolyRealizableWithSilentOn.of_isPolyRealizableOn
    (isPolyRealizableOn_call hquery hanswer htag out_le) (hinl id id)).mapWith hmul

/-! ## A call on the left summand -/

/-- The answer map of the call `n` over `counter + y`: `n` plus the answer, and `0` at the silent
answer. -/
def answerSilent : ℕ × (counter + y.{0, 0}).Idx → ℕ
  | (n, ⟨.inl _, direction⟩) => Nat.add n direction
  | (_, ⟨.inr _, _⟩) => 0

/-- Numbers by their value, with the silent encodings of the interface. -/
abbrev bdCall : DynComputation.Boundary polySize (counter + y.{0, 0}) ℕ ℕ :=
  ⟨id, id, silentPos, silentIdx⟩

/-- The call `n`, answered by some `b ≤ n` and returning `n + b`, has a polynomial run with silent
calls on every input, made on the left summand of `counter + y`. -/
example : IsPolyRealizableWithSilentOn polySize bdCall allows Set.univ fun n =>
    FreeM.lift (P := counter) n >>= fun direction => pure (n + direction) := by
  refine isPolyRealizableWithSilentOn_call (bd := bdCall) (query := id) (answer := answerSilent)
    ⟨1, 1, fun n => le_one_mul_succ_pow_one le_rfl⟩ ⟨1, 1, ?_⟩ (htagSilent _ _)
    ⟨fun n => n + n, (isPolyBounded_size _).add (isPolyBounded_size _), ?_⟩
  · rintro ⟨n, ⟨_ | _, direction⟩⟩
    · exact le_one_mul_succ_pow_one (Nat.add_le_add_left (Nat.le_add_left _ _) n)
    · exact Nat.zero_le _
  · intro n _ direction hallows
    exact Nat.add_le_add_left hallows n

end PFunctor.DerivationTest

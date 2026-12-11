/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Loop.Iterate
public import PolyFun.Realizability.Loop.List
public import PolyFunTest.Realizability.PolyRunClosure

/-!
# Loop checks

On the fixture `polySize` of `PolyFunTest/Realizability/PolyRunClosure.lean`, over its interface
whose positions and answers are natural numbers, with the call `0` between iterations, and with
every loop on the domain `Set.univ`:
- a counter loop, `PolyRun.iterateM`, repeats `n` times the call at the input `n`, answered by some
  `b` at most `n`, and returns the last answer. Its step reads the input. Counts are their own
  sizes, so they meet `StepClass.IsNatRep`, the value never grows past `n`, which is the
  invariant, and the steps left are the rank;
- a list search, `PolyRun.findSomeM?`, calls each element of the input list in turn, answered by
  some `b` at most that element, and stops at the first nonzero answer. A list has as its size the
  sum of its elements plus its length, so it meets `StepClass.IsListRep`;
- a fold, `PolyRun.foldlM`, adds to an accumulator the answers to calls at the elements of the
  input list. The accumulator plus the size of the rest of the list stays at most the size of the
  list, which is the invariant;
- with every answer allowed, a counted loop repeats `n` times the call at `n`, from the value `0`,
  and multiplies the value by the answer. The step's run exists on the pairs whose value is `0`,
  and no polynomial run on every pair extends its realization. The invariant, that the value is
  `0`, puts every step in that domain.

The steps of the search and the fold ignore the input: they are runs on the element, or on the
accumulator and the element, precomposed with the second projection. Each run's machine implements
the program that the loop theorems name, with the call `0` after each step that continues. These
checks fail if a loop combinator gains a hypothesis that this class cannot meet together with the
others, or if the step stops reading the input. The last loop also fails if a loop combinator asks
for its step's run at every input, rather than at the loop states of its invariant.
-/

@[expose] public section

namespace PFunctor.PolyRunLoopTest

open DynSystem DynSystem.DynComputation StepClass PolyRunClosureTest

/-! ## Boundaries over the counter interface -/

/-- Positions as their own sizes, and an answer index as the sum of its parts. -/
def bdOf {α β : Type} (inputRep : polySize.Str α) (outRep : polySize.Str β) :
    DynComputation.Boundary polySize counter α β :=
  ⟨inputRep, outRep, id, fun index => index.1 + index.2⟩

/-- The tag test holds on every boundary over the counter interface. -/
theorem htagOf {α β : Type} (inputRep : polySize.Str α) (outRep : polySize.Str β) :
    (Lens.id counter).IsAdmissible polySize (bdOf inputRep outRep) (bdOf inputRep outRep).pos
      (bdOf inputRep outRep).idx where
  onPos := polySize.id_mem _
  onPull := ⟨1, 1, by
    rintro ⟨value | exposed, index⟩
    · exact Nat.zero_le _
    · change HasOption.option (bdOf inputRep outRep).idx
        ((Lens.id counter).pullHeadIdx β (Sum.inr exposed, index)) ≤ _
      by_cases h : index.1 = exposed
      · subst h
        rw [show (Lens.id counter).pullHeadIdx β (Sum.inr index.1, index) = some index from
          (Lens.id counter).pullHeadIdx_inr_toFunA β index.1 index.2]
        exact le_one_mul_succ_pow_one (Nat.le_add_left _ _)
      · rw [Lens.pullHeadIdx_inr_of_ne _ _ _ h]
        exact Nat.zero_le _⟩

/-- The answer indices of the call `x` are at most twice `x`. -/
theorem idx_le_of {α : Type} {s : Set α} (inputRep : polySize.Str α) (query : α → ℕ)
    (hquery : ∀ input, query input ≤ inputRep input) :
    ∃ bound : α → ℕ, IsPolyBounded (C := polySize) inputRep bound ∧
      ∀ input ∈ s, ∀ direction, allows (query input) direction →
        HasSize.size (C := polySize) (fun index : counter.Idx => index.1 + index.2)
          ⟨query input, direction⟩ ≤ bound input :=
  ⟨fun input => 2 * inputRep input, ⟨2, 1, fun input => by
    change 2 * inputRep input ≤ 2 * (inputRep input + 1) ^ 1
    rw [pow_one]
    omega⟩, fun input _ direction hallows => by
    change query input + direction ≤ 2 * inputRep input
    have hquery' := hquery input
    have hdirection := Nat.add_le_add_left (n := direction) (m := query input) hallows 0
    omega⟩

/-- A constant map has size zero. -/
theorem hzero {α : Type} (inputRep : polySize.Str α) :
    polySize.Hom inputRep (id : polySize.Str counter.A) fun _ => (0 : ℕ) :=
  isPolyBounded_const (C := sizes) inputRep 0

/-! ## A counter loop -/

/-- Counts are their own sizes. -/
theorem natRep : IsNatRep (C := polySize) (id : polySize.Str ℕ) where
  cases_mem := ⟨1, 1, fun count => le_one_mul_succ_pow_one (by
    change Sum.elim id id (if count = 0 then Sum.inl count else Sum.inr (count - 1)) ≤ count
    split
    · exact le_rfl
    · exact Nat.sub_le count 1)⟩
  size_mono _ _ hle := hle

/-- The answer to a call is the answer index's direction. -/
theorem hanswerDirection {α : Type} (inputRep : polySize.Str α) :
    polySize.Hom (HasProd.prod inputRep fun index : counter.Idx => index.1 + index.2) id
      fun x : α × counter.Idx => x.2.2 :=
  ⟨1, 1, fun x => le_one_mul_succ_pow_one (by
    change x.2.2 ≤ inputRep x.1 + (x.2.1 + x.2.2)
    exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _))⟩

/-- Counts and values are their own sizes. -/
abbrev bdCount : DynComputation.Boundary polySize counter ℕ ℕ := bdOf id id

/-- The step reads the input paired with the value, whose size is the sum of the two. -/
abbrev bdStep : DynComputation.Boundary polySize counter (ℕ × ℕ) ℕ :=
  bdCount.withInput (HasProd.prod bdCount.input bdCount.out)

/-- The call at the input, returning its answer. -/
noncomputable def stepRun : PolyRun polySize bdStep allows Set.univ :=
  PolyRun.call (bd := bdStep) (query := fun x : ℕ × ℕ => x.1)
    (HasProd.fst_mem (C := polySize) id id) (hanswerDirection (HasProd.prod id id))
    (htagOf (HasProd.prod id id) id)
    (PolyRun.exists_size_answer_le_of_size_idx_le (bd := bdStep) (allows := allows)
      (query := fun x : ℕ × ℕ => x.1) (hanswerDirection (HasProd.prod id id))
      (idx_le_of (HasProd.prod id id) _ fun x => Nat.le_add_right x.1 x.2))

theorem implements_stepRun : stepRun.machine.Implements fun x =>
    (FreeM.lift (P := counter) x.1).bind fun direction => FreeM.pure direction :=
  PolyRun.implements_call _ _ _ _

/-- `n` times, the call at `n`, returning its answer. The value stays at most `n`. -/
noncomputable def counterRun : PolyRun polySize bdCount allows Set.univ :=
  PolyRun.iterateM (tick := (0 : ℕ)) natRep stepRun implements_stepRun (hzero _) (htagOf id id)
    (polySize.id_mem _) (polySize.id_mem _) (fun input value _ => value ≤ input)
    (fun _ _ => le_rfl) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ hallows => hallows)
    ⟨id, isPolyBounded_size (C := polySize) id, fun _ _ _ _ _ hvalue => hvalue⟩
    (fun _ _ left => left)
    (fun _ _ _ _ _ _ => FreeM.wpFold_demonicUnder_of_forall _ (fun _ => Nat.lt_succ_self _) _)
    ⟨id, isPolyBounded_size (C := polySize) id, fun _ _ => le_rfl⟩

example : counterRun.machine.Implements fun n =>
    Nat.iterateM n (fun _ =>
      ((FreeM.lift (P := counter) n).bind fun direction => FreeM.pure direction).bind
        fun value' => (FreeM.lift (P := counter) 0).bind fun _ => FreeM.pure value') n := by
  unfold counterRun
  exact PolyRun.implements_iterateM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ## A list search -/

/-- A list has as its size the sum of its elements plus its length. -/
def listSize : polySize.Str (List ℕ) := fun list => (list.map (· + 1)).sum

/-- Lists of numbers, with each element adding one more than itself to the size. -/
theorem listRep : IsListRep (C := polySize) (id : polySize.Str ℕ) listSize where
  cases_mem := ⟨1, 1, fun list => le_one_mul_succ_pow_one (by
    rcases list with _ | ⟨head, tail⟩
    · exact Nat.zero_le _
    · change head + listSize tail ≤ listSize (head :: tail)
      simp only [listSize, List.map_cons, List.sum_cons]
      omega)⟩
  size_lt_size_cons head tail := by
    change listSize tail < listSize (head :: tail)
    simp only [listSize, List.map_cons, List.sum_cons]
    omega

/-- A present value is its own size, and an absent one has size zero. -/
theorem hfound : polySize.Hom (HasOption.option (id : polySize.Str ℕ))
    (HasSum.sum (HasOption.option (id : polySize.Str ℕ)) id)
      fun found => found.elim (Sum.inl found) Sum.inr :=
  ⟨1, 1, fun found => le_one_mul_succ_pow_one (by rcases found with _ | _ <;> exact le_rfl)⟩

/-- A nonzero answer is found, and a zero answer is not. -/
theorem hanswerFound :
    polySize.Hom (HasProd.prod id fun index : counter.Idx => index.1 + index.2)
      (HasOption.option (id : polySize.Str ℕ))
      fun x : ℕ × counter.Idx => if x.2.2 = 0 then none else some x.2.2 :=
  ⟨1, 1, fun x => le_one_mul_succ_pow_one (by
    change Option.elim (if x.2.2 = 0 then none else some x.2.2) 0 id ≤ x.1 + (x.2.1 + x.2.2)
    split
    · exact Nat.zero_le _
    · exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _))⟩

/-- Lists as the sums of their elements plus their lengths, and numbers as their own sizes. -/
abbrev bdList : DynComputation.Boundary polySize counter (List ℕ) ℕ := bdOf listSize id

/-- The step of the search: the call at an element, finding its answer when it is nonzero. -/
noncomputable def findStepRun :
    PolyRun polySize ((bdList.withInput id).withOut (HasOption.option id)) allows Set.univ :=
  PolyRun.call (bd := (bdList.withInput id).withOut (HasOption.option id)) (query := id)
    (polySize.id_mem _) hanswerFound (htagOf id (HasOption.option id))
    (PolyRun.exists_size_answer_le_of_size_idx_le
      (bd := (bdList.withInput id).withOut (HasOption.option id)) (allows := allows)
      (query := id) hanswerFound (idx_le_of id id fun _ => le_rfl))

theorem implements_findStepRun : findStepRun.machine.Implements fun head =>
    (FreeM.lift (P := counter) head).bind fun direction =>
      FreeM.pure (if direction = 0 then none else some direction) :=
  PolyRun.implements_call _ _ _ _

/-- The search over the input list for the first element whose call has a nonzero answer. -/
noncomputable def searchRun :
    PolyRun polySize (bdList.withOut (HasOption.option id)) allows Set.univ :=
  PolyRun.findSomeM? (tick := (0 : ℕ)) listRep hfound
    (findStepRun.precomp (HasProd.snd_mem (C := polySize) listSize id))
    (PolyRun.implements_precomp _ _ implements_findStepRun)
    (hzero _) (htagOf listSize (HasOption.option id)) (polySize.id_mem _) fun _ _ _ _ => trivial

example : searchRun.machine.Implements fun list =>
    list.findSomeM? fun head =>
      ((FreeM.lift (P := counter) head).bind fun direction =>
        FreeM.pure (if direction = 0 then none else some direction)).bind fun found =>
          found.elim ((FreeM.lift (P := counter) 0).bind fun _ => FreeM.pure none) fun value =>
            FreeM.pure (some value) :=
  PolyRun.implements_findSomeM? _ _ _ _ _ _ _ _

/-! ## A fold -/

/-- The accumulator and the answer to the call at an element. -/
theorem hanswerAdd :
    polySize.Hom (HasProd.prod (HasProd.prod id id) fun index : counter.Idx => index.1 + index.2)
      id fun x : (ℕ × ℕ) × counter.Idx => x.1.1 + x.2.2 :=
  ⟨1, 1, fun x => le_one_mul_succ_pow_one (by
    change x.1.1 + x.2.2 ≤ (x.1.1 + x.1.2) + (x.2.1 + x.2.2)
    omega)⟩

/-- The step of the fold: the call at the element, adding its answer to the accumulator. -/
noncomputable def addStepRun :
    PolyRun polySize (bdList.withInput (HasProd.prod id id)) allows Set.univ :=
  PolyRun.call (bd := bdList.withInput (HasProd.prod id id)) (query := fun x : ℕ × ℕ => x.2)
    (HasProd.snd_mem (C := polySize) id id) hanswerAdd (htagOf (HasProd.prod id id) id)
    (PolyRun.exists_size_answer_le_of_size_idx_le (bd := bdList.withInput (HasProd.prod id id))
      (allows := allows) (query := fun x : ℕ × ℕ => x.2) hanswerAdd
      (idx_le_of (HasProd.prod id id) _ fun x => Nat.le_add_left x.2 x.1))

theorem implements_addStepRun : addStepRun.machine.Implements fun x =>
    (FreeM.lift (P := counter) x.2).bind fun direction => FreeM.pure (x.1 + direction) :=
  PolyRun.implements_call _ _ _ _

/-- The sum of the answers to the calls at the elements of the input list. The accumulator plus the
size of the rest of the list stays at most the size of the list. -/
noncomputable def sumRun : PolyRun polySize bdList allows Set.univ :=
  PolyRun.foldlM (tick := (0 : ℕ)) listRep
    (addStepRun.precomp (HasProd.snd_mem (C := polySize) listSize (HasProd.prod id id)))
    (PolyRun.implements_precomp _ _ implements_addStepRun) (hzero _)
    (htagOf listSize id) (init := fun _ => 0) (isPolyBounded_const (C := sizes) listSize 0)
    (polySize.id_mem _) (fun list acc rest => acc + listSize rest ≤ listSize list)
    (fun _ _ => (Nat.zero_add _).le) (fun _ _ _ _ _ _ _ => trivial)
    (fun list _ acc head tail _ hacc direction hallows => by
      have hdirection := Nat.add_le_add_left (n := direction) (m := head) hallows 0
      change acc + listSize (head :: tail) ≤ listSize list at hacc
      change acc + direction + listSize tail ≤ listSize list
      simp only [listSize, List.map_cons, List.sum_cons] at hacc ⊢
      omega)
    ⟨listSize, isPolyBounded_size (C := polySize) listSize, fun _ _ _ _ _ hacc =>
      (Nat.le_add_right _ _).trans hacc⟩

example : sumRun.machine.Implements fun list =>
    list.foldlM (fun acc head =>
      ((FreeM.lift (P := counter) head).bind fun direction => FreeM.pure (acc + direction)).bind
        fun acc' => (FreeM.lift (P := counter) 0).bind fun _ => FreeM.pure acc') 0 :=
  PolyRun.implements_foldlM _ _ _ _ _ _ _ _ _ _ _ _

/-! ## A step on a smaller domain -/

/-- The answer to a call times the value, on the input paired with the value. -/
theorem hanswerScale : polySize.Hom (HasProd.prod bdStep.input bdStep.idx) bdStep.out
    fun x : (ℕ × ℕ) × counter.Idx => x.1.2 * x.2.2 :=
  ⟨1, 2, fun x => by
    change x.1.2 * x.2.2 ≤ 1 * (x.1.1 + x.1.2 + (x.2.1 + x.2.2) + 1) ^ 2
    rw [one_mul, sq]
    exact Nat.mul_le_mul (by omega) (by omega)⟩

/-- With every answer allowed, the call at the input that returns the value times its answer. Its
results are `0` at the pairs whose value is `0`. -/
noncomputable def scaleStepRun : PolyRun polySize bdStep (fun _ _ => True) {x | x.2 = 0} :=
  PolyRun.call (bd := bdStep) (query := fun x : ℕ × ℕ => x.1)
    (HasProd.fst_mem (C := polySize) id id) hanswerScale (htagOf (HasProd.prod id id) id)
    ⟨fun _ => 0, isPolyBounded_const _ 0, fun x (hx : x.2 = 0) direction _ => by
      change x.2 * direction ≤ 0
      rw [hx, zero_mul]⟩

theorem implements_scaleStepRun : scaleStepRun.machine.Implements fun x =>
    (FreeM.lift (P := counter) x.1).bind fun direction => FreeM.pure (x.2 * direction) :=
  PolyRun.implements_call _ _ _ _

/-- With every answer allowed, no polynomial run on every pair extends the realization of the
scaled call: from the pair `(0, 1)` the call `0` reaches the result `space (0, 1) + 1`. -/
theorem not_exists_polyRun_scaleCall :
    ¬∃ R : PolyRun polySize bdStep (fun _ _ => True) Set.univ,
      R.toRealization = Realization.call (bd := bdStep) (query := fun x : ℕ × ℕ => x.1)
        (HasProd.fst_mem (C := polySize) id id) hanswerScale (htagOf (HasProd.prod id id) id) := by
  rintro ⟨⟨realization, _, _, _, space, space_le, _⟩, hR⟩
  subst hR
  have h := space_le (0, 1) trivial (Sum.inr (1 * (space (0, 1) + 1)))
    (.step (view_call_inl _ _ (0, 1)) (space (0, 1) + 1) trivial (.refl _))
  change 1 * (space (0, 1) + 1) ≤ space (0, 1) at h
  omega

/-- `n` times, the scaled call at `n`, from the value `0`. The value stays `0`, which puts every
step in the domain of `scaleStepRun`. -/
noncomputable def scaleRun : PolyRun polySize bdCount (fun _ _ => True) Set.univ :=
  PolyRun.iterateM (tick := (0 : ℕ)) natRep scaleStepRun implements_scaleStepRun (hzero _)
    (htagOf id id) (polySize.id_mem _) (hzero _) (fun _ value _ => value = 0) (fun _ _ => rfl)
    (fun _ _ _ _ _ hvalue => hvalue)
    (fun _ _ _ _ _ hvalue direction _ => by
      rw [hvalue]
      exact zero_mul direction)
    ⟨fun _ => 0, isPolyBounded_const (C := polySize) _ 0, fun _ _ _ _ _ hvalue => hvalue.le⟩
    (fun _ _ left => left)
    (fun _ _ _ _ _ _ => FreeM.wpFold_demonicUnder_of_forall _ (fun _ => Nat.lt_succ_self _) _)
    ⟨id, isPolyBounded_size (C := polySize) id, fun _ _ => le_rfl⟩

example : scaleRun.machine.Implements fun n =>
    Nat.iterateM n (fun value =>
      ((FreeM.lift (P := counter) n).bind fun direction => FreeM.pure (value * direction)).bind
        fun value' => (FreeM.lift (P := counter) 0).bind fun _ => FreeM.pure value') 0 := by
  unfold scaleRun
  exact PolyRun.implements_iterateM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end PFunctor.PolyRunLoopTest

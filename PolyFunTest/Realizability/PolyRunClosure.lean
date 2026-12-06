/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.PolyRunClosure

/-!
# Polynomial-run combinator checks

The fixture `polySize` represents a type by a size function on it and admits exactly the maps whose
output size is polynomial in their input size. Its sizes are nontrivial: a natural number has size
itself. Every mixin of the combinators holds on it.

On it, over an interface whose positions and answers are natural numbers, with every run on the
domain `Set.univ`:
- the call `n`, answered by some `b ≤ n` and returning `n + b`, meets every hypothesis of
  `PolyRun.call`, including the tag test. The bound on its results comes from the bound on its
  answer indices, by `PolyRun.exists_size_answer_le_of_size_idx_le`;
- postcomposing it with squaring gives a run whose machine implements the mapped program
  (`PolyRun.mapResult`), and the successor map gives a run (`PolyRun.ofFn`);
- the call `n`, then a call at its result `v`, answered by some `b ≤ v`, that also reads `n` and
  returns `n + b`, then the successor and squaring, meet the hypotheses of
  `PolyRun.seqCompWithInput`, `PolyRun.seqComp`, `PolyRun.ofFn` and `PolyRun.mapResult` together,
  and the two calls take at most two rounds;
- `PolyRun.branch` runs the call `n / 2` on an even input and the successor on an odd one, in the
  rounds of the branch that runs, on every input by `PolyRun.mono`. With the test that
  `IsDistributive.withInput_mem` pairs with the input, both branches also read the input;
- with no answer allowed, the call still builds;
- with every answer allowed, the call `n` that returns the smaller of `n` and its answer builds,
  although no polynomial bounds its answer indices;
- with every answer allowed, no polynomial run extends the realization of the call that returns
  its answer, so `PolyRun.call` cannot drop its bound on results;
- `PolyRun.inl` embeds the call into the left summand of a sum of two such interfaces, and
  `PolyRun.wrap` embeds it under a relation whose contract needs a proof.

These checks fail if a combinator gains a hypothesis that this class cannot meet together with the
others. The rounds checks fail if `seqCompWithInput` takes more rounds than its two calls, or if
`branch` takes other rounds than those of the branch that runs.
-/

@[expose] public section

namespace PFunctor.PolyRunClosureTest

open DynSystem DynSystem.DynComputation StepClass

/-! ## The fixture -/

/-- A linear bound in the shape of `IsPolyBounded`. -/
theorem le_one_mul_succ_pow_one {n m : ℕ} (h : n ≤ m) : n ≤ 1 * (m + 1) ^ 1 := by
  rw [pow_one, one_mul]
  exact h.trans (Nat.le_succ m)

/-- Every function, with a size function as the representation of a type. It carries the sizes
that `polySize` bounds. -/
def sizes : StepClass.{0, 0} where
  Str A := A → ℕ
  Hom _ _ _ := True
  id_mem _ := trivial
  comp_mem _ _ := trivial

instance : sizes.HasSize where
  size a x := a x

/-- The maps whose output size is polynomial in their input size. -/
def polySize : StepClass.{0, 0} where
  Str A := A → ℕ
  Hom a b f := IsPolyBounded (C := sizes) a fun x => b (f x)
  id_mem a := isPolyBounded_size (C := sizes) a
  comp_mem {_ _ _ _ b d f g} hf hg := by
    obtain ⟨c, e, h⟩ := hg
    exact (hf.mul_succ_pow c e).mono fun x => h (f x)

instance : polySize.HasProd where
  prod a b xy := a xy.1 + b xy.2
  fst_mem a b := ⟨1, 1, fun xy => le_one_mul_succ_pow_one (Nat.le_add_right (a xy.1) (b xy.2))⟩
  snd_mem a b := ⟨1, 1, fun xy => le_one_mul_succ_pow_one (Nat.le_add_left (b xy.2) (a xy.1))⟩
  pair_mem hf hg := hf.add hg

instance : polySize.HasSum where
  sum a b := Sum.elim a b
  inl_mem a _ := isPolyBounded_size (C := sizes) a
  inr_mem _ b := isPolyBounded_size (C := sizes) b
  elim_mem {_ _ _ _ _ _ _ _} hf hg := by
    obtain ⟨c₁, e₁, h₁⟩ := hf
    obtain ⟨c₂, e₂, h₂⟩ := hg
    refine ⟨c₁ + c₂, max e₁ e₂, ?_⟩
    rintro (x | y)
    · exact (h₁ x).trans (Nat.mul_le_mul (Nat.le_add_right _ _)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
    · exact (h₂ y).trans (Nat.mul_le_mul (Nat.le_add_left _ _)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))

instance : polySize.HasOption where
  option a o := o.elim 0 a
  omap_mem {_ _ _ _ _} hf := by
    obtain ⟨c, e, h⟩ := hf
    refine ⟨c, e, ?_⟩
    rintro (_ | x)
    · exact Nat.zero_le _
    · exact h x
  none_mem _ _ := ⟨0, 0, fun _ => Nat.zero_le _⟩
  obindCtx_mem {_ _ _ _ _ _ _} hk := by
    obtain ⟨c, e, h⟩ := hk
    refine ⟨c, e, ?_⟩
    rintro ⟨_ | j, x⟩
    · exact Nat.zero_le _
    · exact h (j, x)
  some_mem a := isPolyBounded_size (C := sizes) a

instance : polySize.IsDistributive where
  distrib_mem _ _ _ := (isPolyBounded_size (C := sizes) _).mono (by
    rintro ⟨x | y, z⟩ <;> exact le_rfl)

instance : polySize.HasSize where
  size a x := a x

instance : polySize.IsPolySize where
  size_hom h := h
  size_prod_le _ _ := ⟨1, 1, fun _ _ => le_one_mul_succ_pow_one le_rfl⟩
  size_sum_payload _ _ := ⟨1, 1, fun value => le_one_mul_succ_pow_one (by cases value <;> rfl)⟩
  size_option_payload _ := ⟨1, 1, fun value => le_one_mul_succ_pow_one (by cases value <;> rfl)⟩

/-! ## A call over a counter interface -/

/-- An interface whose positions and answers are natural numbers. -/
abbrev counter : PFunctor.{0, 0} := ⟨ℕ, fun _ => ℕ⟩

/-- Natural numbers as their own sizes, and an answer index as the sum of its parts. -/
def bd : DynComputation.Boundary polySize counter ℕ ℕ :=
  ⟨id, id, id, fun index => index.1 + index.2⟩

/-- The answers to the call `n` are the numbers up to `n`. -/
def allows : ∀ position, counter.B position → Prop := fun position direction => direction ≤ position

theorem hquery : polySize.Hom bd.input bd.pos (id : ℕ → counter.A) :=
  polySize.id_mem bd.input

theorem hanswer : polySize.Hom (HasProd.prod bd.input bd.idx) bd.out
    fun x : ℕ × counter.Idx => x.1 + x.2.2 :=
  ⟨1, 1, fun x => le_one_mul_succ_pow_one (by
    change x.1 + x.2.2 ≤ x.1 + (x.2.1 + x.2.2)
    omega)⟩

theorem htag : (Lens.id counter).IsAdmissible polySize bd bd.pos bd.idx where
  onPos := polySize.id_mem bd.pos
  onPull := ⟨1, 1, by
    rintro ⟨value | exposed, index⟩
    · exact Nat.zero_le _
    · change HasOption.option bd.idx ((Lens.id counter).pullHeadIdx ℕ (Sum.inr exposed, index)) ≤ _
      by_cases h : index.1 = exposed
      · subst h
        rw [show (Lens.id counter).pullHeadIdx ℕ (Sum.inr index.1, index) = some index from
          (Lens.id counter).pullHeadIdx_inr_toFunA ℕ index.1 index.2]
        exact le_one_mul_succ_pow_one (Nat.le_add_left _ _)
      · rw [Lens.pullHeadIdx_inr_of_ne _ _ _ h]
        exact Nat.zero_le _⟩

theorem idx_le {s : Set ℕ} : ∃ bound : ℕ → ℕ, IsPolyBounded bd.input bound ∧
    ∀ input ∈ s, ∀ direction, allows (id input) direction →
      HasSize.size bd.idx ⟨id input, direction⟩ ≤ bound input :=
  ⟨fun n => 2 * n, ⟨2, 1, fun n => by
    change 2 * n ≤ 2 * (n + 1) ^ 1
    rw [pow_one]
    omega⟩, fun input _ _ hallows =>
    (Nat.add_le_add_left hallows input).trans (le_of_eq (two_mul input).symm)⟩

/-- The call `n`, answered by some `b ≤ n`, returning `n + b`. -/
noncomputable def callRun : PolyRun polySize bd allows Set.univ :=
  PolyRun.call hquery hanswer htag (PolyRun.exists_size_answer_le_of_size_idx_le hanswer idx_le)

/-- The realization of `callRun` as a run from the charge bound of its one call. -/
noncomputable def callRunOfChargeBound : PolyRun polySize bd allows Set.univ :=
  PolyRun.ofChargeBound callRun.toRealization
    (PolyRun.implements_call hquery hanswer htag
      (PolyRun.exists_size_answer_le_of_size_idx_le hanswer idx_le))
    (fun _ => 1) (isPolyBounded_const _ 1) (fun _ _ => by simp) callRun.space callRun.space_le
    callRun.space_poly

example (n : ℕ) : callRunOfChargeBound.rounds n = 1 := rfl

theorem hsquare : polySize.Hom bd.out bd.out fun n : ℕ => n * n :=
  ⟨1, 2, fun n => by
    change n * n ≤ 1 * (n + 1) ^ 2
    rw [one_mul, sq]
    exact Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)⟩

example : (callRun.mapResult hsquare).machine.Implements fun n =>
    FreeM.map (fun m => m * m) ((FreeM.lift n).bind fun direction => FreeM.pure (n + direction)) :=
  callRun.implements_mapResult hsquare (PolyRun.implements_call hquery hanswer htag _)

theorem hsucc : polySize.Hom bd.input bd.out fun n : ℕ => n + 1 :=
  ⟨1, 1, fun n => by
    change n + 1 ≤ 1 * (n + 1) ^ 1
    simp⟩

/-- The successor map, in no rounds. -/
def succRun : PolyRun polySize bd allows Set.univ :=
  PolyRun.ofFn hsucc

/-- With no answer allowed, the call still builds. -/
noncomputable def silentCallRun : PolyRun polySize bd (fun _ _ => False) Set.univ :=
  PolyRun.call hquery hanswer htag ⟨fun _ => 0, isPolyBounded_const _ 0, fun _ _ _ h => h.elim⟩

/-! ## Sequential composition that keeps the input -/

/-- The second call reads the first call's result `v` with the input `n`: it calls `v`, answered by
some `b ≤ v`, and returns `n + b`. -/
theorem hquery₂ : polySize.Hom (bd.strongMid bd.out).input (bd.strongMid bd.out).pos
    fun x : ℕ × ℕ => (x.1 : counter.A) :=
  ⟨1, 1, fun x => le_one_mul_succ_pow_one (Nat.le_add_right x.1 x.2)⟩

theorem hanswer₂ : polySize.Hom (HasProd.prod (bd.strongMid bd.out).input (bd.strongMid bd.out).idx)
    (bd.strongMid bd.out).out fun x : (ℕ × ℕ) × counter.Idx => x.1.2 + x.2.2 :=
  ⟨1, 1, fun x => le_one_mul_succ_pow_one (by
    change x.1.2 + x.2.2 ≤ (x.1.1 + x.1.2) + (x.2.1 + x.2.2)
    omega)⟩

theorem htag₂ : (Lens.id counter).IsAdmissible polySize (bd.strongMid bd.out) bd.pos bd.idx :=
  ⟨htag.onPos, htag.onPull⟩

/-- The second call. Its result `n + b` is at most the size `v + n` of its input. -/
noncomputable def call₂Run : PolyRun polySize (bd.strongMid bd.out) allows Set.univ :=
  PolyRun.call hquery₂ hanswer₂ htag₂ ⟨fun x => x.1 + x.2, isPolyBounded_size _,
    fun x _ _ hallows => (Nat.add_le_add_left hallows x.2).trans (Nat.add_comm x.2 x.1).le⟩

theorem hsuccMid : polySize.Hom (bd.mid bd.out).input (bd.mid bd.out).out fun n : ℕ => n + 1 :=
  hsucc

/-- The call `n`, then the call at its result that also reads `n`, then the successor, then
squaring. Every combinator's hypotheses hold together on `polySize`. -/
noncomputable def chainRun : PolyRun polySize bd allows Set.univ :=
  ((callRun.seqCompWithInput call₂Run fun _ _ _ _ _ _ => Set.mem_univ _).seqComp
    (PolyRun.ofFn hsuccMid) fun _ _ _ _ _ _ => Set.mem_univ _).mapResult hsquare

example : chainRun.machine.Implements fun n =>
    FreeM.map (fun m => m * m)
      ((((FreeM.lift n).bind fun direction => FreeM.pure (n + direction)).bind fun v =>
        (FreeM.lift v).bind fun direction => FreeM.pure (n + direction)).bind fun m =>
          FreeM.pure (m + 1)) :=
  PolyRun.implements_mapResult _ hsquare
    (PolyRun.implements_seqComp _ _ _
      (PolyRun.implements_seqCompWithInput callRun call₂Run _
        (PolyRun.implements_call hquery hanswer htag _)
        (PolyRun.implements_call hquery₂ hanswer₂ htag₂ _))
      (PolyRun.implements_ofFn hsuccMid))

/-- The two calls take at most two rounds: one for the first call and one for the second, at every
result of the first. -/
example (n : ℕ) :
    (callRun.seqCompWithInput call₂Run fun _ _ _ _ _ _ => Set.mem_univ _).rounds n ≤ 2 := by
  rw [PolyRun.seqCompWithInput_rounds]
  simp only [callRun, call₂Run, PolyRun.call_rounds]
  exact Nat.add_le_add_left (ciSup_le' fun _ => le_rfl) 1

/-! ## Case analysis -/

/-- An even input `n` goes left with payload `n / 2`, an odd one goes right with payload `n`. -/
def halveOrKeep (n : ℕ) : ℕ ⊕ ℕ :=
  if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr n

theorem hhalveOrKeep : polySize.Hom bd.input (HasSum.sum bd.input bd.input) halveOrKeep :=
  ⟨1, 1, fun n => le_one_mul_succ_pow_one (by
    dsimp only [halveOrKeep]
    split
    · exact Nat.div_le_self n 2
    · exact le_rfl)⟩

/-- The call `n / 2` on an even input, the successor on an odd one. -/
noncomputable def branchRun : PolyRun polySize (bd.withInput bd.input) allows Set.univ :=
  (callRun.branch (inputRep := bd.input) succRun hhalveOrKeep).mono (by intro _ _; simp)

example : branchRun.machine.Implements fun n =>
    Sum.elim (fun m => (FreeM.lift m).bind fun direction => FreeM.pure (m + direction))
      (fun m => FreeM.pure (m + 1)) (halveOrKeep n) :=
  callRun.implements_branch (inputRep := bd.input) succRun hhalveOrKeep
    (PolyRun.implements_call hquery hanswer htag _) (PolyRun.implements_ofFn hsucc)

/-- The branch that runs sets the rounds: one for the call on an even input, none for the
successor on an odd one. -/
example : branchRun.rounds 4 = 1 ∧ branchRun.rounds 3 = 0 := by
  simp [branchRun]
  simp [callRun, succRun, halveOrKeep]

theorem hsumPair : polySize.Hom (HasProd.prod bd.input bd.input) bd.out
    fun x : ℕ × ℕ => x.1 + x.2 :=
  ⟨1, 1, fun _ => le_one_mul_succ_pow_one le_rfl⟩

/-- The payload paired with the input returns their sum. -/
def sumPairRun : PolyRun polySize ((bd.strongMid bd.out).withInput (HasProd.prod bd.input bd.input))
    allows Set.univ :=
  PolyRun.ofFn hsumPair

/-- Both branches read the input, through the test that pairs each payload with it. On an even
input `n` the run makes the call at `n / 2` that also reads `n`, and on an odd one it returns
`n + n`. -/
noncomputable def inputBranchRun :
    PolyRun polySize ((bd.strongMid bd.out).withInput bd.input) allows Set.univ :=
  (call₂Run.branch sumPairRun (IsDistributive.withInput_mem hhalveOrKeep)).mono
    (by intro _ _; simp)

example : inputBranchRun.machine.Implements fun n =>
    Sum.elim (fun x : ℕ × ℕ => (FreeM.lift x.1).bind fun direction => FreeM.pure (x.2 + direction))
      (fun x : ℕ × ℕ => FreeM.pure (x.1 + x.2)) (Sum.map (·, n) (·, n) (halveOrKeep n)) :=
  call₂Run.implements_branch sumPairRun (IsDistributive.withInput_mem hhalveOrKeep)
    (PolyRun.implements_call hquery₂ hanswer₂ htag₂ _) (PolyRun.implements_ofFn hsumPair)

/-! ## Every answer allowed -/

/-- With every answer allowed, no polynomial bounds the answer indices of the call `n`. -/
theorem not_exists_idx_le :
    ¬∃ bound : ℕ → ℕ, IsPolyBounded bd.input bound ∧
      ∀ (input : ℕ) (direction : counter.B input),
        HasSize.size bd.idx ⟨input, direction⟩ ≤ bound input := by
  rintro ⟨bound, -, hbound⟩
  have h := hbound 0 (bound 0 + 1)
  change 0 + (bound 0 + 1) ≤ bound 0 at h
  omega

theorem hmin : polySize.Hom (HasProd.prod bd.input bd.idx) bd.out
    fun x : ℕ × counter.Idx => min x.1 x.2.2 :=
  ⟨1, 1, fun x => le_one_mul_succ_pow_one (by
    change min x.1 x.2.2 ≤ x.1 + (x.2.1 + x.2.2)
    omega)⟩

/-- With every answer allowed, the call `n` that returns the smaller of `n` and its answer. Its
results are at most `n`. -/
noncomputable def minCallRun : PolyRun polySize bd (fun _ _ => True) Set.univ :=
  PolyRun.call hquery hmin htag
    ⟨fun n => n, isPolyBounded_size bd.input,
      fun input _ direction _ => min_le_left input direction⟩

theorem hsnd : polySize.Hom (HasProd.prod bd.input bd.idx) bd.out
    fun x : ℕ × counter.Idx => x.2.2 :=
  ⟨1, 1, fun x => le_one_mul_succ_pow_one (by
    change x.2.2 ≤ x.1 + (x.2.1 + x.2.2)
    exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _))⟩

/-- With every answer allowed, no polynomial run extends the realization of the call that returns
its answer: the call `0` reaches the result `space 0 + 1`. -/
theorem not_exists_polyRun_call_snd :
    ¬∃ R : PolyRun polySize bd (fun _ _ => True) Set.univ,
      R.toRealization = Realization.call hquery hsnd htag := by
  rintro ⟨⟨realization, _, _, _, space, space_le, _⟩, hR⟩
  subst hR
  have h := space_le 0 trivial (Sum.inr (space 0 + 1))
    (.step (view_call_inl _ _ 0) (space 0 + 1) trivial (.refl _))
  change space 0 + 1 ≤ space 0 at h
  omega

/-! ## Embedding into a sum of interfaces -/

/-- The answers allowed on either summand of `counter + counter`. -/
def allowsSum : ∀ position, (counter + counter).B position → Prop
  | Sum.inl position, direction => allows position direction
  | Sum.inr position, direction => allows position direction

/-- Positions of the sum have the size of their payload. -/
def posSum : polySize.Str (counter + counter).A := Sum.elim id id

/-- Answer indices of the sum have the size of their payload. -/
def idxSum : polySize.Str (counter + counter).Idx
  | ⟨Sum.inl position, direction⟩ => Nat.add position direction
  | ⟨Sum.inr position, direction⟩ => Nat.add position direction

theorem hinl : (Lens.inl (P := counter) (Q := counter)).IsAdmissible polySize bd posSum idxSum where
  onPos := ⟨1, 1, fun _ => le_one_mul_succ_pow_one le_rfl⟩
  onPull := ⟨1, 1, by
    rintro ⟨value | exposed, index⟩
    · exact Nat.zero_le _
    · change HasOption.option bd.idx
        ((Lens.inl (P := counter) (Q := counter)).pullHeadIdx ℕ (Sum.inr exposed, index)) ≤ _
      by_cases h : index.1 = Sum.inl exposed
      · obtain ⟨position, direction⟩ := index
        dsimp only at h
        subst h
        rw [show (Lens.inl (P := counter) (Q := counter)).pullHeadIdx ℕ
            (Sum.inr exposed, ⟨Sum.inl exposed, direction⟩) = some ⟨exposed, direction⟩ from
          (Lens.inl (P := counter) (Q := counter)).pullHeadIdx_inr_toFunA ℕ exposed direction]
        exact le_one_mul_succ_pow_one (Nat.le_add_left _ _)
      · rw [Lens.pullHeadIdx_inr_of_ne _ _ _ h]
        exact Nat.zero_le _⟩

example : (PolyRun.inl (allowsPQ := allowsSum) callRun hinl).machine.Implements fun n =>
    ((FreeM.lift n).bind fun direction => FreeM.pure (n + direction)).mapLens Lens.inl :=
  PolyRun.implements_inl (allowsPQ := allowsSum) callRun hinl
    (PolyRun.implements_call hquery hanswer htag _)

/-- On the left summand, the answers to the call `n` are those that `allows` admits for `n / 2`:
the numbers up to `n / 2`. No answer is allowed on the right summand. -/
def allowsHalf : ∀ position, (counter + counter).B position → Prop
  | Sum.inl position, direction => allows (position / 2) direction
  | Sum.inr _, _ => False

/-- The call embedded into the left summand, where its contract holds because `n / 2 ≤ n`. -/
noncomputable def halfCallRun :
    PolyRun polySize (bd.withInterface posSum idxSum) allowsHalf Set.univ :=
  callRun.wrap hinl fun position _ hallows => Nat.le_trans hallows (Nat.div_le_self position 2)

end PFunctor.PolyRunClosureTest

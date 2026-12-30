/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.Selected
public import PolyFun.PFunctor.Supply.Sample

/-!
# The finder as a program

`PFunctor.OpSpec.finder S ν` is the probability that a finder returns a selected tree of `S`.
This module writes the finder as a program and proves that this is its success probability.

At a request the finder draws an answer by the request itself, and runs below it. If that run
finds nothing, the finder stops. Otherwise it searches the other answers: its state is the
request dissected into the answers already tried, each with what was found below it, and the
answers not yet tried, as in McBride's dissection of a container [McB08] (see
`REFERENCES.md`). It draws the next answer uniformly from those not yet tried, runs below
it, and stops once the answers that found something contain a marked set, or none are left.

The answers below the tried answers are independent runs, so a run of the search is a sampled
supply of results, one for each answer, read in the order of the draws
(`PFunctor.Supply.sample`). Sampling first and reading on demand agree under a commutative
specification, and the success and the count of runs are read off the sampled supply.

For the display of sets of `k a` answers under uniform answers, each answer is run with
probability at most `k a` over the number of answers, whatever the results below the answers. So
the expected number of runs is at most the fold of the answer measures scaled by `k`, the expected
product of the thresholds along a path. For a program that asks a fixed list of requests in turn
this is the product of the thresholds of the requests.

## Main definitions

* `PFunctor.Draw`: requests for a uniform draw from a nonempty finite set of answers.
* `PFunctor.OpSpec.finderRun`: the program's requests answered by `ν`, draws uniform.
* `PFunctor.FreeM.search`: the search of the answers not yet tried.
* `PFunctor.FreeM.findBelow`: the finder at one request.
* `PFunctor.Display.Selector` decides when the successful answers support a configuration and
  picks one. For sets of a prescribed size, `Display.Selector.subsetsOfCard` uses a list of answers.
* `PFunctor.FreeM.findWith` returns a selected tree and the number of runs using a supplied
  selector. `PFunctor.FreeM.find` supplies a classical selector for any display.

## Main statements

* `PFunctor.FreeM.wpFold_findBelow_success`: at one request the finder succeeds with probability
  `OpSpec.finder S ν`.
* `PFunctor.FreeM.wpFold_find_success`: the finder of a program succeeds with probability the
  fold of `OpSpec.finder S ν`.
* `PFunctor.FreeM.wpFold_search_count_le`: the search runs each answer with probability at most
  the remaining threshold over one more than the number of other answers that found something.
* `PFunctor.FreeM.wpFold_findBelow_count_le`: at one request the expected number of runs is at
  most `k` times the average below an answer.
* `PFunctor.FreeM.wpFold_find_count_le`: the expected number of runs is at most the fold of the
  answer measures scaled by the thresholds.
* `PFunctor.FreeM.wpFold_find_sample_count_le`: over a fixed list of requests the expected number
  of runs is at most the product of the thresholds.
-/

public section

open MeasureTheory
open scoped ENNReal

universe uA uB uC uD uF uQ uR v w

namespace PFunctor

variable {P : PFunctor.{uA, uB}}

/-- Requests for a uniform draw from a nonempty finite set of answers to a request of `P`. -/
@[expose]
def Draw (P : PFunctor.{uA, uB}) : PFunctor.{max uA uB, uB} :=
  ⟨Σ a : P.A, {U : Finset (P.B a) // U.Nonempty}, fun q => q.2.val⟩

/-- The interface of the finder's runs: the requests of `P`, and uniform draws from its sets of
answers. -/
abbrev withDraw (P : PFunctor.{uA, uB}) : PFunctor.{max uA uB, uB} :=
  P + Draw P

namespace OpSpec

variable [∀ a, Fintype (P.B a)] [∀ a, MeasurableSpace (P.B a)]

/-- The specification of the finder's runs: a request of the program is answered by `ν`, and a
draw is uniform on its set. -/
@[expose]
noncomputable def finderRun (ν : (a : P.A) → Measure (P.B a)) : OpSpec P.withDraw ℝ≥0∞
  | .inl a => fun k => ∑ b : P.B a, ν a {b} * k b
  | .inr q => fun k => ∑ b : q.2.val, ((q.2.val.card : ℝ≥0∞)⁻¹ * k b)

variable (ν : (a : P.A) → Measure (P.B a))

theorem finderRun_inl (a : P.A) (k : P.B a → ℝ≥0∞) :
    finderRun ν (.inl a) k = ∑ b, ν a {b} * k b :=
  rfl

theorem finderRun_inr (q : (Draw P).A) (k : q.2.val → ℝ≥0∞) :
    finderRun ν (.inr q) k = ∑ b : q.2.val, ((q.2.val.card : ℝ≥0∞)⁻¹ * k b) :=
  rfl

theorem finderRun_mono : (finderRun ν).Monotone
  | .inl _, _, _, h => Finset.sum_le_sum fun b _ => mul_le_mul_right (h b) _
  | .inr _, _, _, h => Finset.sum_le_sum fun b _ => mul_le_mul_right (h b) _

theorem finderRun_add (q : P.withDraw.A) (f g : P.withDraw.B q → ℝ≥0∞) :
    (finderRun ν q fun b => f b + g b) = finderRun ν q f + finderRun ν q g := by
  rcases q with a | q
  · simp only [finderRun, mul_add, Finset.sum_add_distrib]
  · simp only [finderRun, mul_add, Finset.sum_add_distrib]

theorem finderRun_const_mul (c : ℝ≥0∞) (q : P.withDraw.A) (f : P.withDraw.B q → ℝ≥0∞) :
    (finderRun ν q fun b => c * f b) = c * finderRun ν q f := by
  rcases q with a | q
  · simp only [finderRun, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · simp only [finderRun, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem finderRun_commutative : (finderRun ν).Commutative := by
  intro q q' k
  rcases q with a | q <;> rcases q' with a' | q' <;>
  · simp only [finderRun, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem finderRun_affine [∀ a, MeasurableSingletonClass (P.B a)]
    [∀ a, IsProbabilityMeasure (ν a)] : (finderRun ν).Affine := by
  intro q t
  rcases q with a | ⟨a, U, hU⟩
  · simp only [finderRun, ← Finset.sum_mul, sum_measure_singleton, Finset.coe_univ,
      measure_univ, one_mul]
  · simp only [finderRun, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      ← mul_assoc]
    rw [ENNReal.mul_inv_cancel (by exact_mod_cast hU.card_ne_zero) (ENNReal.natCast_ne_top _),
      one_mul]

end OpSpec

/-- The display of sets of `k a` answers contains a marked set in a finite set of answers
exactly when the set has at least `k a` answers. -/
theorem Display.containsMarked_subsetsOfCard_coe_iff (k : P.A → ℕ) (a : P.A) (R : Finset (P.B a)) :
    (Display.subsetsOfCard k).ContainsMarked a ↑R ↔ k a ≤ R.card := by
  rw [Display.containsMarked_subsetsOfCard_iff]
  constructor
  · rintro ⟨s, hs, hsR⟩
    exact hs ▸ Finset.card_le_card (by exact_mod_cast hsR)
  · intro h
    obtain ⟨s, hsR, hs⟩ := Finset.exists_subset_card_eq h
    exact ⟨s, hs, by exact_mod_cast hsR⟩

/-- Data for finding a configuration whose marks all belong to a given finite set of
answers. Search tests the set after each successful draw and selects a witness only at the end. -/
structure Display.Selector (S : Display.{uA, uB, uC, uD} P) where
  /-- Can the search stop? -/
  test : ∀ a, DecidablePred fun R : Finset (P.B a) => S.ContainsMarked a ↑R
  /-- Select one configuration supported by the successful answers. -/
  pick : ∀ a (R : Finset (P.B a)), S.ContainsMarked a ↑R →
    {c : S.position a // ∀ b, Nonempty (S.direction a c b) → b ∈ R}

/-- Classical selection for an arbitrary display. -/
@[expose]
noncomputable def Display.Selector.classical (S : Display.{uA, uB, uC, uD} P) : S.Selector where
  test _ := Classical.decPred _
  pick _ _ h := ⟨h.choose, h.choose_spec⟩

/-- Select the first `k a` successful answers in a fixed enumeration. The stopping test
uses only the cardinality of the set. The enumeration can come from the answer sampler. -/
@[expose]
def Display.Selector.subsetsOfCard [∀ a, DecidableEq (P.B a)] (k : P.A → ℕ)
    (pool : ∀ a, List (P.B a)) (nodup : ∀ a, (pool a).Nodup) (complete : ∀ a b, b ∈ pool a) :
    (Display.subsetsOfCard k).Selector where
  test a R := decidable_of_iff (k a ≤ R.card)
    (Display.containsMarked_subsetsOfCard_coe_iff k a R).symm
  pick a R h := by
    -- The search stops at exactly the threshold for positive k, so it needs no enumeration.
    by_cases heq : R.card = k a
    · exact ⟨⟨R, heq⟩, fun _ ⟨⟨hb⟩⟩ => hb⟩
    let l := (pool a).filter fun b => decide (b ∈ R)
    have hl : l.Nodup := (nodup a).filter _
    have he : l.toFinset = R := by ext b; simp [l, complete]
    have hk := (Display.containsMarked_subsetsOfCard_coe_iff k a R).mp h
    have hn : k a ≤ l.length := by rwa [← List.toFinset_card_of_nodup hl, he]
    refine ⟨⟨(l.take (k a)).toFinset, ?_⟩, ?_⟩
    · rw [List.toFinset_card_of_nodup hl.take, List.length_take, min_eq_left hn]
    · rintro b ⟨⟨hb⟩⟩
      have hm : b ∈ l := List.mem_of_mem_take (List.mem_toFinset.mp hb)
      exact he ▸ List.mem_toFinset.mpr hm

/-! ## Counting the runs of a search -/

section Counting

/-- Removing a second element from a set changes the count of the elements that satisfy `t`
below a first by whether the second satisfies `t`. -/
private theorem card_filter_erase_erase {β : Type*} [DecidableEq β] (V : Finset β) (t : β → Prop)
    [DecidablePred t] {j b : β} (hb : b ∈ V.erase j) :
    (((V.erase b).erase j).filter t).card + (if t b then 1 else 0) =
      ((V.erase j).filter t).card := by
  rw [Finset.erase_right_comm, Finset.filter_erase]
  by_cases htb : t b
  · rw [ite_eq_left htb, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hb, htb⟩)]
    have : 0 < ((V.erase j).filter t).card := Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨hb, htb⟩⟩
    omega
  · rw [ite_eq_right htb, Finset.erase_eq_of_notMem (fun h => htb (Finset.mem_filter.1 h).2),
      add_zero]

/-- The scalar step of the search bound: with `n` answers left, `m` of them other than a fixed
one found something, and `r ≥ 1` still to find, drawing one answer and continuing keeps the
fixed answer's weight at most `r / (m + 1)`. -/
private theorem inv_mul_le_div (n m r : ℕ) (hr : 1 ≤ r) (hmn : m + 1 ≤ n) :
    (n : ℝ≥0∞)⁻¹ * (1 + ((m : ℝ≥0∞) * (((r - 1 : ℕ) : ℝ≥0∞) / (m : ℕ)) +
      ((n - 1 - m : ℕ) : ℝ≥0∞) * ((r : ℝ≥0∞) / (m + 1 : ℕ)))) ≤ (r : ℝ≥0∞) / (m + 1 : ℕ) := by
  have hm1 : ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hfirst : (m : ℝ≥0∞) * (((r - 1 : ℕ) : ℝ≥0∞) / (m : ℕ)) ≤ ((r - 1 : ℕ) : ℝ≥0∞) :=
    ENNReal.mul_div_le
  have hr' : (1 : ℝ≥0∞) + ((r - 1 : ℕ) : ℝ≥0∞) =
      ((m + 1 : ℕ) : ℝ≥0∞) * ((r : ℝ≥0∞) / (m + 1 : ℕ)) := by
    rw [ENNReal.mul_div_cancel hm1 (ENNReal.natCast_ne_top _)]
    exact_mod_cast (show 1 + (r - 1) = r by omega)
  calc (n : ℝ≥0∞)⁻¹ * (1 + ((m : ℝ≥0∞) * (((r - 1 : ℕ) : ℝ≥0∞) / (m : ℕ)) +
        ((n - 1 - m : ℕ) : ℝ≥0∞) * ((r : ℝ≥0∞) / (m + 1 : ℕ))))
      ≤ (n : ℝ≥0∞)⁻¹ * (1 + (((r - 1 : ℕ) : ℝ≥0∞) +
        ((n - 1 - m : ℕ) : ℝ≥0∞) * ((r : ℝ≥0∞) / (m + 1 : ℕ)))) := by gcongr
    _ = (n : ℝ≥0∞)⁻¹ * ((((m + 1 : ℕ) : ℝ≥0∞) + ((n - 1 - m : ℕ) : ℝ≥0∞)) *
        ((r : ℝ≥0∞) / (m + 1 : ℕ))) := by rw [← add_assoc, hr', add_mul]
    _ = (r : ℝ≥0∞) / (m + 1 : ℕ) := by
      rw [show ((m + 1 : ℕ) : ℝ≥0∞) + ((n - 1 - m : ℕ) : ℝ≥0∞) = n by
        exact_mod_cast (show m + 1 + (n - 1 - m) = n by omega), ← mul_assoc,
        ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top _), one_mul]

/-- Exchange of the sums over a drawn element and another one. -/
private theorem sum_erase_comm {β : Type*} [DecidableEq β] (U : Finset β) (F : β → β → ℝ≥0∞) :
    ∑ b ∈ U, ∑ j ∈ U.erase b, F b j = ∑ j ∈ U, ∑ b ∈ U.erase j, F b j :=
  Finset.sum_comm' fun b j => by
    simp only [Finset.mem_erase]
    tauto

/-- **The search bound at one draw.** With `r ≥ 1` successes still to find among `U`, weighting
each answer `j` by `r` over one more than the number of other answers of `U` satisfying `t`
bounds one uniform draw from `U` followed by the same weights for the answers left. -/
private theorem sum_search_step_le {β : Type*} [DecidableEq β] (U : Finset β) (t : β → Prop)
    [DecidablePred t] (c : β → ℝ≥0∞) {r : ℕ} (hr : 1 ≤ r) :
    ∑ b ∈ U, (U.card : ℝ≥0∞)⁻¹ * (c b + ∑ j ∈ U.erase b, c j *
        (((r - if t b then 1 else 0 : ℕ) : ℝ≥0∞) /
          ((((U.erase b).erase j).filter t).card + 1 : ℕ))) ≤
      ∑ j ∈ U, c j * ((r : ℝ≥0∞) / (((U.erase j).filter t).card + 1 : ℕ)) := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [sum_erase_comm U, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  set m := ((U.erase j).filter t).card with hm
  -- The terms below a draw, by whether the drawn answer satisfies `t`.
  have hw : ∀ b ∈ U.erase j, (((r - if t b then 1 else 0 : ℕ) : ℝ≥0∞) /
      ((((U.erase b).erase j).filter t).card + 1 : ℕ)) =
      if t b then ((r - 1 : ℕ) : ℝ≥0∞) / (m : ℕ) else (r : ℝ≥0∞) / (m + 1 : ℕ) := by
    intro b hb
    have h := card_filter_erase_erase U t hb
    by_cases htb : t b
    · rw [ite_eq_left htb] at h ⊢
      rw [h, ite_eq_left htb]
    · rw [ite_eq_right htb, add_zero] at h
      rw [ite_eq_right htb, ite_eq_right htb, Nat.sub_zero, h]
  have hsum : ∑ b ∈ U.erase j, (U.card : ℝ≥0∞)⁻¹ * (c j * (((r - if t b then 1 else 0 : ℕ) :
      ℝ≥0∞) / ((((U.erase b).erase j).filter t).card + 1 : ℕ))) =
      c j * ((U.card : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) * (((r - 1 : ℕ) : ℝ≥0∞) / (m : ℕ)) +
        ((U.card - 1 - m : ℕ) : ℝ≥0∞) * ((r : ℝ≥0∞) / (m + 1 : ℕ)))) := by
    rw [Finset.sum_congr rfl fun b hb => by rw [hw b hb], ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not (U.erase j) t]
    simp only [Finset.sum_ite_of_true (fun _ h => (Finset.mem_filter.1 h).2),
      Finset.sum_ite_of_false (fun _ h => (Finset.mem_filter.1 h).2), Finset.sum_const,
      nsmul_eq_mul]
    have hcard := Finset.card_filter_add_card_filter_not (s := U.erase j) t
    rw [Finset.card_erase_of_mem hj] at hcard
    rw [show ((U.erase j).filter fun b => ¬ t b).card = U.card - 1 - m by omega]
    ring
  rw [hsum, ← mul_assoc, mul_comm _ (c j), mul_assoc, ← mul_add]
  gcongr
  have hmn : m + 1 ≤ U.card := by
    have := Finset.card_filter_le (U.erase j) t
    rw [Finset.card_erase_of_mem hj] at this
    have := Finset.card_pos.2 ⟨j, hj⟩
    omega
  calc (U.card : ℝ≥0∞)⁻¹ + (U.card : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) * (((r - 1 : ℕ) : ℝ≥0∞) / (m : ℕ)) +
        ((U.card - 1 - m : ℕ) : ℝ≥0∞) * ((r : ℝ≥0∞) / (m + 1 : ℕ)))
      = (U.card : ℝ≥0∞)⁻¹ * (1 + ((m : ℝ≥0∞) * (((r - 1 : ℕ) : ℝ≥0∞) / (m : ℕ)) +
        ((U.card - 1 - m : ℕ) : ℝ≥0∞) * ((r : ℝ≥0∞) / (m + 1 : ℕ)))) := by ring
    _ ≤ _ := inv_mul_le_div U.card m r hr hmn

/-- **The bound at the first draw.** A uniform first draw, followed, when the drawn answer
satisfies `t`, by the search weights for `k - 1` more, weights each answer by at most
`k` over the number of answers. -/
private theorem sum_first_le {β : Type*} [Fintype β] [DecidableEq β] (t : β → Prop)
    [DecidablePred t]
    (c : β → ℝ≥0∞) {k : ℕ} (hk : 1 ≤ k) :
    ∑ b, (Fintype.card β : ℝ≥0∞)⁻¹ * (c b + if t b then ∑ j ∈ Finset.univ.erase b, c j *
        (((k - 1 : ℕ) : ℝ≥0∞) / ((((Finset.univ.erase b).erase j).filter t).card + 1 : ℕ))
        else 0) ≤
      ∑ j, c j * ((k : ℝ≥0∞) / Fintype.card β) := by
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.mul_sum]
  rw [show (∑ b, if t b then ∑ j ∈ Finset.univ.erase b, (Fintype.card β : ℝ≥0∞)⁻¹ * (c j *
      (((k - 1 : ℕ) : ℝ≥0∞) / ((((Finset.univ.erase b).erase j).filter t).card + 1 : ℕ)))
      else 0) = ∑ b, ∑ j ∈ Finset.univ.erase b, if t b then (Fintype.card β : ℝ≥0∞)⁻¹ * (c j *
      (((k - 1 : ℕ) : ℝ≥0∞) / ((((Finset.univ.erase b).erase j).filter t).card + 1 : ℕ)))
      else 0 from Finset.sum_congr rfl fun b _ => by split_ifs <;> simp,
    sum_erase_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  set M := ((Finset.univ.erase j).filter t).card with hM
  have hsum : (∑ b ∈ Finset.univ.erase j, if t b then (Fintype.card β : ℝ≥0∞)⁻¹ * (c j *
      (((k - 1 : ℕ) : ℝ≥0∞) / ((((Finset.univ.erase b).erase j).filter t).card + 1 : ℕ)))
      else 0) = (Fintype.card β : ℝ≥0∞)⁻¹ * (c j * ((M : ℝ≥0∞) *
        (((k - 1 : ℕ) : ℝ≥0∞) / (M : ℕ)))) := by
    rw [← Finset.sum_filter, Finset.sum_congr rfl fun b hb => by
      rw [show (((Finset.univ.erase b).erase j).filter t).card + 1 = M by
        have h := card_filter_erase_erase Finset.univ t (Finset.mem_filter.1 hb).1
        rw [ite_eq_left (Finset.mem_filter.1 hb).2] at h
        exact h], Finset.sum_const, nsmul_eq_mul, ← hM]
    ring
  rw [hsum]
  calc (Fintype.card β : ℝ≥0∞)⁻¹ * c j + (Fintype.card β : ℝ≥0∞)⁻¹ * (c j * ((M : ℝ≥0∞) *
        (((k - 1 : ℕ) : ℝ≥0∞) / (M : ℕ))))
      ≤ (Fintype.card β : ℝ≥0∞)⁻¹ * c j + (Fintype.card β : ℝ≥0∞)⁻¹ * (c j *
        ((k - 1 : ℕ) : ℝ≥0∞)) := by gcongr; exact ENNReal.mul_div_le
    _ = c j * ((k : ℝ≥0∞) / Fintype.card β) := by
      rw [ENNReal.div_eq_inv_mul, ← mul_add, ← mul_one (c j), mul_assoc, ← mul_add, one_mul,
        show (1 : ℝ≥0∞) + ((k - 1 : ℕ) : ℝ≥0∞) = k by
          exact_mod_cast (show 1 + (k - 1) = k by omega)]
      ring

end Counting

namespace FreeM

/-! ## Folds of linear specifications -/

section Linear

variable {Q : PFunctor.{uQ, uR}} {Ψ : OpSpec Q ℝ≥0∞} {β : Type v}

/-- A specification that adds sums and keeps zero folds a finite sum of postconditions to the sum
of the folds. -/
theorem wpFold_finset_sum
    (hadd : ∀ q (f g : Q.B q → ℝ≥0∞), (Ψ q fun b => f b + g b) = Ψ q f + Ψ q g)
    (hzero : ∀ q, (Ψ q fun _ => 0) = 0) {ι : Type*} (s : Finset ι) (x : FreeM Q β)
    (f : ι → β → ℝ≥0∞) : wpFold Ψ x (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, wpFold Ψ x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wpFold_const hzero x
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (wpFold_add hadd x _ _).trans (by rw [ih])

/-- A specification that commutes with scaling folds a scaled postcondition to the scaled
fold. -/
theorem wpFold_const_mul_of
    (hmul : ∀ (c : ℝ≥0∞) q (f : Q.B q → ℝ≥0∞), (Ψ q fun b => c * f b) = c * Ψ q f)
    (c : ℝ≥0∞) (x : FreeM Q β) (f : β → ℝ≥0∞) :
    wpFold Ψ x (fun z => c * f z) = c * wpFold Ψ x f := by
  simpa only [smul_eq_mul] using wpFold_smul (M := ℝ≥0∞) (c := c)
    (fun q k => by simpa only [smul_eq_mul] using hmul c q k) x f

/-- Under a linear affine specification, a postcondition that takes `u` where `c` holds and `v`
elsewhere folds to `p * u + (1 - p) * v`, with `p` the fold of the indicator of `c`. -/
theorem wpFold_ite_eq_mul_add
    (hadd : ∀ q (f g : Q.B q → ℝ≥0∞), (Ψ q fun b => f b + g b) = Ψ q f + Ψ q g)
    (hmul : ∀ (c : ℝ≥0∞) q (f : Q.B q → ℝ≥0∞), (Ψ q fun b => c * f b) = c * Ψ q f)
    (haff : Ψ.Affine) (x : FreeM Q β) (c : β → Prop) [DecidablePred c] (u v : ℝ≥0∞) :
    wpFold Ψ x (fun z => if c z then u else v) =
      wpFold Ψ x (fun z => if c z then 1 else 0) * u +
        (1 - wpFold Ψ x (fun z => if c z then 1 else 0)) * v := by
  have hsplit : (fun z => if c z then u else v) = fun z =>
      u * (if c z then 1 else 0) + v * (if c z then 0 else 1) :=
    funext fun z => by by_cases hz : c z <;> simp [hz]
  have hone : wpFold Ψ x (fun z => if c z then (1 : ℝ≥0∞) else 0) +
      wpFold Ψ x (fun z => if c z then 0 else 1) = 1 := by
    rw [← wpFold_add hadd]
    refine (congrArg (wpFold Ψ x) (funext fun z => ?_)).trans (wpFold_const (fun q => haff q 1) x)
    by_cases hz : c z <;> simp [hz]
  have hle : wpFold Ψ x (fun z => if c z then (1 : ℝ≥0∞) else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq hone)
  have hrest : wpFold Ψ x (fun z => if c z then (0 : ℝ≥0∞) else 1) =
      1 - wpFold Ψ x (fun z => if c z then 1 else 0) :=
    ENNReal.eq_sub_of_add_eq hle (by rwa [add_comm] at hone)
  rw [hsplit, wpFold_add hadd, wpFold_const_mul_of hmul, wpFold_const_mul_of hmul, hrest,
    mul_comm u, mul_comm v]

end Linear

/-- Along the program that asks each request of a list in turn, the fold of the answer measures
scaled by the thresholds is the product of the thresholds. -/
theorem wpFold_lintegral_smul_sample [DecidableEq P.A] [∀ a, MeasurableSpace (P.B a)]
    (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsProbabilityMeasure (ν a)] (k : P.A → ℕ) :
    ∀ l : List P.A, wpFold (OpSpec.lintegral fun a => (k a : ℝ≥0∞) • ν a) (Supply.sample l)
      (fun _ => 1) = (l.map fun a => (k a : ℝ≥0∞)).prod
  | [] => rfl
  | a :: l => by
      rw [Supply.wpFold_sample_cons]
      simp only [wpFold_lintegral_smul_sample ν k l]
      rw [OpSpec.lintegral_apply, lintegral_const, smul_apply, measure_univ, smul_eq_mul,
        mul_one, List.map_cons, List.prod_cons, mul_comm]

/-! ## The finder's specification and the results below a request -/

/-- The interface whose requests are the answers to `a` and whose answers are the results of the
runs below them: what was found, and the number of runs. -/
abbrev Results (a : P.A) (G : P.B a → Type w) : PFunctor.{uB, w} :=
  ⟨P.B a, fun b => Option (G b) × ℕ⟩

section FinderRun

variable [∀ a, Fintype (P.B a)] [∀ a, MeasurableSpace (P.B a)] (ν : (a : P.A) → Measure (P.B a))

theorem wpFold_finderRun_add {β : Type v} (x : FreeM P.withDraw β) (f g : β → ℝ≥0∞) :
    wpFold (OpSpec.finderRun ν) x (fun z => f z + g z) =
      wpFold (OpSpec.finderRun ν) x f + wpFold (OpSpec.finderRun ν) x g :=
  wpFold_add (OpSpec.finderRun_add ν) x f g

theorem wpFold_finderRun_const_mul {β : Type v} (c : ℝ≥0∞) (x : FreeM P.withDraw β)
    (f : β → ℝ≥0∞) :
    wpFold (OpSpec.finderRun ν) x (fun z => c * f z) = c * wpFold (OpSpec.finderRun ν) x f :=
  wpFold_const_mul_of (OpSpec.finderRun_const_mul ν) c x f

variable {a : P.A} {G : P.B a → Type w}
  (child : (b : P.B a) → FreeM P.withDraw (Option (G b) × ℕ))

/-- The specification of the results below the answers to `a`: a result is the run below the
answer, under the finder's specification. -/
noncomputable abbrev resultSpec : OpSpec (Results a G) ℝ≥0∞ :=
  OpSpec.pullback (P := Results a G) child (OpSpec.finderRun ν)

theorem pullback_finderRun_add (b : P.B a) (f g : Option (G b) × ℕ → ℝ≥0∞) :
    (resultSpec ν child b fun r => f r + g r) =
      resultSpec ν child b f + resultSpec ν child b g :=
  wpFold_finderRun_add ν (child b) f g

theorem pullback_finderRun_const_mul (c : ℝ≥0∞) (b : P.B a) (f : Option (G b) × ℕ → ℝ≥0∞) :
    (resultSpec ν child b fun r => c * f r) =
      c * resultSpec ν child b f :=
  wpFold_finderRun_const_mul ν c (child b) f

theorem pullback_finderRun_commutative :
    (resultSpec ν child).Commutative :=
  fun b b' k => wpFold_comm (OpSpec.finderRun_commutative ν) (child b) (child b') k

theorem pullback_finderRun_mono : (resultSpec ν child).Monotone :=
  fun b _ _ h => wpFold_mono (OpSpec.finderRun_mono ν) (child b) h

theorem wpFold_resultSpec_const_mul {β : Type*} (c : ℝ≥0∞) (x : FreeM (Results a G) β)
    (f : β → ℝ≥0∞) :
    wpFold (resultSpec ν child) x (fun z => c * f z) = c * wpFold (resultSpec ν child) x f :=
  wpFold_const_mul_of (Q := Results a G) (pullback_finderRun_const_mul ν child) c x f

variable [∀ a, MeasurableSingletonClass (P.B a)] [∀ a, IsProbabilityMeasure (ν a)]

theorem wpFold_finderRun_const {β : Type v} (x : FreeM P.withDraw β) (t : ℝ≥0∞) :
    wpFold (OpSpec.finderRun ν) x (fun _ => t) = t :=
  wpFold_const (fun q => OpSpec.finderRun_affine ν q t) x

theorem wpFold_finderRun_const_add {β : Type v} (x : FreeM P.withDraw β) (t : ℝ≥0∞)
    (f : β → ℝ≥0∞) :
    wpFold (OpSpec.finderRun ν) x (fun z => t + f z) = t + wpFold (OpSpec.finderRun ν) x f := by
  rw [wpFold_finderRun_add, wpFold_finderRun_const]

theorem pullback_finderRun_affine : (resultSpec ν child).Affine :=
  fun b t => wpFold_finderRun_const ν (child b) t

theorem wpFold_resultSpec_finset_sum {β : Type*} {ι : Type*} (s : Finset ι)
    (x : FreeM (Results a G) β) (f : ι → β → ℝ≥0∞) :
    wpFold (resultSpec ν child) x (fun z => ∑ i ∈ s, f i z) =
      ∑ i ∈ s, wpFold (resultSpec ν child) x (f i) :=
  wpFold_finset_sum (Q := Results a G) (pullback_finderRun_add ν child)
    (fun b => pullback_finderRun_affine ν child b 0) s x f

theorem wpFold_resultSpec_const_add {β : Type*} (x : FreeM (Results a G) β) (t : ℝ≥0∞)
    (f : β → ℝ≥0∞) :
    wpFold (resultSpec ν child) x (fun z => t + f z) = t + wpFold (resultSpec ν child) x f := by
  rw [wpFold_add (P := Results a G) (pullback_finderRun_add ν child),
    wpFold_const (fun b => pullback_finderRun_affine ν child b t)]

end FinderRun

variable [∀ a, Fintype (P.B a)] [∀ a, DecidableEq (P.B a)]

/-! ## The search below a request -/

/-- The answers whose run found something. -/
@[expose]
def foundSet {a : P.A} {G : P.B a → Type w} (found : (b : P.B a) → Option (G b)) :
    Finset (P.B a) :=
  Finset.univ.filter fun b => (found b).isSome

/-- **The search below a request.** The state is the request dissected into the answers already
tried, with what was found below each (`found`), and the answers `U` not yet tried. Until the
answers that found something satisfy `done`, an answer is drawn uniformly from `U` and run by
`child`. The output is the final state and the number of runs. -/
@[expose]
def search {a : P.A} {G : P.B a → Type w}
    (child : (b : P.B a) → FreeM P.withDraw (Option (G b) × ℕ))
    (done : Finset (P.B a) → Prop) [DecidablePred done]
    (found : (b : P.B a) → Option (G b)) (U : Finset (P.B a)) :
    FreeM P.withDraw (((b : P.B a) → Option (G b)) × ℕ) :=
  if h : done (foundSet found) ∨ ¬ U.Nonempty then FreeM.pure (found, 0)
  else FreeM.liftBind (Sum.inr ⟨a, U, not_not.1 (not_or.1 h).2⟩) fun (b : U) =>
    (child b.val).bind fun r =>
      FreeM.map (fun z => (z.1, r.2 + z.2))
        (search child done (Function.update found b.val r.1) (U.erase b.val))
termination_by U.card
decreasing_by exact Finset.card_erase_lt_of_mem b.property

/-- **The finder at one request.** It draws an answer by the request and runs below it. If that
run finds nothing it stops; otherwise it searches the other answers. It returns what was found
below each answer when the first run found something, and the number of runs. -/
@[expose]
def findBelow (a : P.A) {G : P.B a → Type w}
    (child : (b : P.B a) → FreeM P.withDraw (Option (G b) × ℕ))
    (done : Finset (P.B a) → Prop) [DecidablePred done] :
    FreeM P.withDraw (Option ((b : P.B a) → Option (G b)) × ℕ) :=
  FreeM.liftBind (Sum.inl a) fun (b : P.B a) => (child b).bind fun r =>
    if r.1.isSome then
      FreeM.map (fun z => (some z.1, r.2 + z.2))
        (search child done (Function.update (fun _ => none) b r.1) (Finset.univ.erase b))
    else FreeM.pure (none, r.2)

variable (S : Display.{uA, uB, uC, uD} P) {α : Type v} {F : α → Type uF}

/-- Assemble the selected node from the successful children of one request. -/
@[expose]
def assembleWith (sel : S.Selector) (a : P.A) (rest : P.B a → FreeM P α)
    (found : (b : P.B a) → Option (Display.Selected S F (rest b))) :
    Option (Display.Selected S F (FreeM.liftBind a rest)) :=
  letI := sel.test a (foundSet found)
  if h : S.ContainsMarked a ↑(foundSet found) then
    let c := sel.pick a (foundSet found) h
    some ⟨c.val, fun b d => (found b).get (by simpa [foundSet] using c.property b ⟨d⟩)⟩
  else none

/-- Assemble a node of an arbitrary display using classical selection. -/
@[expose]
noncomputable def assemble (a : P.A) (rest : P.B a → FreeM P α)
    (found : (b : P.B a) → Option (Display.Selected S F (rest b))) :
    Option (Display.Selected S F (FreeM.liftBind a rest)) :=
  assembleWith S (.classical S) a rest found

/-- Search for a selected tree, counting leaf visits. The selector determines which successful
children to keep. Drawing an answer from a finite set is a request in `P.withDraw`. -/
@[expose]
def findWith (sel : S.Selector) (leaf : (x : α) → Option (F x)) :
    (t : FreeM P α) → FreeM P.withDraw (Option (Display.Selected S F t) × ℕ)
  | .pure x => FreeM.pure ((leaf x).map ULift.up, 1)
  | .liftBind a rest =>
      letI := sel.test a
      FreeM.map (fun z => (z.1.bind (assembleWith S sel a rest), z.2))
        (findBelow a (fun b => findWith sel leaf (rest b)) fun R => S.ContainsMarked a ↑R)

/-- Search with classical choice of a supported configuration at each request. -/
@[expose]
noncomputable def find (leaf : (x : α) → Option (F x)) (t : FreeM P α) :
    FreeM P.withDraw (Option (Display.Selected S F t) × ℕ) :=
  findWith S (.classical S) leaf t

/-! ## Results below the answers as a sampled supply -/

/-- The result below `b` in a supply of results: its first entry. -/
@[expose]
def resultAt {a : P.A} {G : P.B a → Type w} (s : Supply (Results a G)) (b : P.B a) :
    Option (G b) × ℕ :=
  (s b).headD (none, 0)

omit [∀ a, Fintype (P.B a)] in
@[simp]
theorem resultAt_cons_self {a : P.A} {G : P.B a → Type w} (s : Supply (Results a G))
    (b : P.B a) (r : Option (G b) × ℕ) : resultAt (s.cons b r) b = r := by
  simp [resultAt]

omit [∀ a, Fintype (P.B a)] in
theorem resultAt_cons_of_ne {a : P.A} {G : P.B a → Type w} (s : Supply (Results a G))
    {b j : P.B a} (r : Option (G b) × ℕ) (h : j ≠ b) : resultAt (s.cons b r) j = resultAt s j := by
  simp [resultAt, Supply.cons_apply_of_ne s b r h]

/-- The answers listed in `U` whose result in `s` found something. -/
@[expose]
def foundIn {a : P.A} {G : P.B a → Type w} (s : Supply (Results a G)) (U : Finset (P.B a)) :
    Finset (P.B a) :=
  U.filter fun b => (resultAt s b).1.isSome

/-- A result put in front at a tried answer moves it from the answers not yet tried to the found
ones. -/
theorem foundSet_union_foundIn_cons {a : P.A} {G : P.B a → Type w}
    (found : (b : P.B a) → Option (G b)) {U : Finset (P.B a)} {b : P.B a} (hb : b ∈ U)
    (hfound : found b = none) (s : Supply (Results a G)) (r : Option (G b) × ℕ) :
    foundSet found ∪ foundIn (s.cons b r) U =
      foundSet (Function.update found b r.1) ∪ foundIn s (U.erase b) := by
  ext j
  by_cases hj : j = b
  · subst hj
    simp [foundSet, foundIn, hfound, hb]
  · simp [foundSet, foundIn, hj, resultAt_cons_of_ne s r hj]

/-- A run that found something at an answer not tried before adds it to the answers that found
something. -/
theorem card_foundSet_update {a : P.A} {G : P.B a → Type w}
    (found : (b : P.B a) → Option (G b))
    {b : P.B a} (hb : found b = none) (o : Option (G b)) :
    (foundSet (Function.update found b o)).card =
      (foundSet found).card + if o.isSome then 1 else 0 := by
  by_cases ho : o.isSome = true
  · have h : foundSet (Function.update found b o) = insert b (foundSet found) := by
      ext j
      by_cases hj : j = b
      · subst hj; simp [foundSet, ho]
      · simp [foundSet, hj]
    rw [h, Finset.card_insert_of_notMem (by simp [foundSet, hb]), ite_eq_left ho]
  · have h : foundSet (Function.update found b o) = foundSet found := by
      ext j
      by_cases hj : j = b
      · subst hj; simp [foundSet, hb, ho]
      · simp [foundSet, hj]
    rw [h, ite_eq_right ho, add_zero]

/-- The list of a finset without one element is its list with that element erased, up to
order. -/
theorem toList_erase_perm {β : Type*} [DecidableEq β] (U : Finset β) (b : β) :
    (U.erase b).toList.Perm (U.toList.erase b) := by
  refine (List.perm_ext_iff_of_nodup (U.erase b).nodup_toList
    (U.nodup_toList.erase b)).2 fun j => ?_
  rw [(U.nodup_toList).mem_erase_iff, Finset.mem_toList, Finset.mem_toList, Finset.mem_erase]

section Success

variable [∀ a, MeasurableSpace (P.B a)] (ν : (a : P.A) → Measure (P.B a))
  [∀ a, MeasurableSingletonClass (P.B a)] [∀ a, IsProbabilityMeasure (ν a)]

variable {a : P.A} {G : P.B a → Type w}
  (child : (b : P.B a) → FreeM P.withDraw (Option (G b) × ℕ))

/-- **The search reads a sampled supply.** The search succeeds with the probability that the
answers found before, together with those of `U` whose result in a supply sampled for `U` found
something, satisfy `done`. -/
theorem wpFold_search_success (done : Finset (P.B a) → Prop) [DecidablePred done]
    (hdone : ∀ ⦃R R'⦄, R ⊆ R' → done R → done R') :
    ∀ (n : ℕ) (U : Finset (P.B a)), U.card = n → ∀ found : (b : P.B a) → Option (G b),
      (∀ b ∈ U, found b = none) →
      wpFold (OpSpec.finderRun ν) (search child done found U)
          (fun z => if done (foundSet z.1) then 1 else 0) =
        wpFold (resultSpec ν child) (Supply.sample U.toList)
          (fun s => if done (foundSet found ∪ foundIn s U) then 1 else 0) := by
  intro n
  induction n with
  | zero =>
      intro U hU found _
      rw [Finset.card_eq_zero.1 hU, search]
      simp [foundIn, Supply.sample]
  | succ n ih =>
      intro U hU found hfound
      rw [search]
      by_cases hd : done (foundSet found)
      · rw [dite_eq_left (Or.inl hd)]
        refine (ite_eq_left hd).trans (Eq.symm ?_)
        refine (congrArg (wpFold _ _) (funext fun s => ite_eq_left
          (hdone Finset.subset_union_left hd))).trans ?_
        exact wpFold_const (fun b => pullback_finderRun_affine ν child b 1) _
      have hne : U.Nonempty := Finset.card_pos.1 (by omega)
      rw [dite_eq_right (by simp [hd, hne])]
      erw [wpFold_liftBind]
      have hstep : ∀ b ∈ U, wpFold (OpSpec.finderRun ν) ((child b).bind fun r =>
          FreeM.map (fun z => (z.1, r.2 + z.2))
            (search child done (Function.update found b r.1) (U.erase b)))
          (fun z => if done (foundSet z.1) then 1 else 0) =
          wpFold (resultSpec ν child) (Supply.sample U.toList)
            (fun s => if done (foundSet found ∪ foundIn s U) then 1 else 0) := by
        intro b hb
        rw [wpFold_bind', Supply.wpFold_sample_of_mem (pullback_finderRun_commutative ν child)
          (Finset.mem_toList.2 hb)]
        refine congrArg (wpFold (OpSpec.finderRun ν) (child b)) (funext fun r => ?_)
        rw [wpFold_map', ih (U.erase b) (by rw [Finset.card_erase_of_mem hb, hU]; rfl) _
          (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                          exact hfound j (Finset.mem_of_mem_erase hj)),
          Supply.wpFold_sample_perm (pullback_finderRun_commutative ν child)
            (toList_erase_perm U b)]
        refine congrArg _ (funext fun s => ?_)
        rw [foundSet_union_foundIn_cons found hb (hfound b hb) s r]
      erw [OpSpec.finderRun_inr]
      simp only [hstep _ (Subtype.prop _)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (by exact_mod_cast hne.card_ne_zero) (ENNReal.natCast_ne_top _),
        one_mul]

/-- The probability that the run below `b` finds something. -/
@[expose]
noncomputable def findProb (b : P.B a) : ℝ≥0∞ :=
  wpFold (OpSpec.finderRun ν) (child b) fun r => if r.1.isSome then 1 else 0

/-- **The answers that found something are independent.** In a supply sampled for distinct
answers, the set of those whose result found something keeps each answer independently, with the
probability that the run below it finds something. -/
theorem wpFold_sample_foundIn :
    ∀ (l : List (P.B a)), l.Nodup → ∀ H : Finset (P.B a) → ℝ≥0∞,
      wpFold (resultSpec ν child) (Supply.sample l) (fun s => H (foundIn s l.toFinset)) =
        ∑ T ∈ l.toFinset.powerset, (∏ b ∈ T, findProb ν child b) *
          (∏ b ∈ l.toFinset \ T, (1 - findProb ν child b)) * H T
  | [], _, H => by simp [Supply.sample, foundIn]
  | b :: l, hl, H => by
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      have hb' : b ∉ l.toFinset := by simpa using hb
      have hcons : ∀ (s : Supply (Results a G)) (r : Option (G b) × ℕ),
          foundIn (s.cons b r) (b :: l).toFinset =
            if r.1.isSome then insert b (foundIn s l.toFinset) else foundIn s l.toFinset := by
        intro s r
        rw [List.toFinset_cons, foundIn, Finset.filter_insert, resultAt_cons_self]
        have : (l.toFinset.filter fun j => (resultAt (s.cons b r) j).1.isSome) =
            foundIn s l.toFinset :=
          Finset.filter_congr fun j hj => by
            rw [resultAt_cons_of_ne s r (fun h => hb' (h ▸ hj))]
        rw [this]
      rw [Supply.wpFold_sample_cons]
      simp only [hcons]
      have hinner : ∀ r : Option (G b) × ℕ,
          wpFold (resultSpec ν child) (Supply.sample l)
              (fun s => H (if r.1.isSome then insert b (foundIn s l.toFinset)
                else foundIn s l.toFinset)) =
            if r.1.isSome = true then
              ∑ T ∈ l.toFinset.powerset, (∏ j ∈ T, findProb ν child j) *
                (∏ j ∈ l.toFinset \ T, (1 - findProb ν child j)) * H (insert b T)
            else ∑ T ∈ l.toFinset.powerset, (∏ j ∈ T, findProb ν child j) *
                (∏ j ∈ l.toFinset \ T, (1 - findProb ν child j)) * H T := by
        intro r
        by_cases hr : r.1.isSome = true
        · simp only [hr, ite_true]
          exact wpFold_sample_foundIn l hl fun T => H (insert b T)
        · simp only [hr]
          exact wpFold_sample_foundIn l hl H
      refine (congrArg (wpFold (OpSpec.finderRun ν) (child b)) (funext hinner)).trans ?_
      rw [wpFold_ite_eq_mul_add (OpSpec.finderRun_add ν) (OpSpec.finderRun_const_mul ν)
        (OpSpec.finderRun_affine ν), List.toFinset_cons, Finset.sum_powerset_insert hb',
        add_comm, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun T hT => ?_
        have hbT : b ∉ T := fun h => hb' (Finset.mem_powerset.1 hT h)
        rw [Finset.insert_sdiff_of_notMem _ hbT, Finset.prod_insert
          (fun h => hb' (Finset.mem_sdiff.1 h).1)]
        simp only [findProb]
        ring
      · refine Finset.sum_congr rfl fun T hT => ?_
        have hbT : b ∉ T := fun h => hb' (Finset.mem_powerset.1 hT h)
        have hsd : insert b l.toFinset \ insert b T = l.toFinset \ T := by
          ext j
          by_cases hj : j = b
          · subst hj; simp [hb']
          · simp [hj]
        rw [hsd, Finset.prod_insert hbT]
        simp only [findProb]
        ring

/-- **The finder at one request succeeds with the finder's probability.** It draws the first
answer from `ν a`, so it succeeds with the expected `ν`-measure of the set of answers that found
something, on the event that the set satisfies `done`. -/
theorem wpFold_findBelow_success (done : Finset (P.B a) → Prop) [hdec : DecidablePred done]
    (hdone : ∀ ⦃R R'⦄, R ⊆ R' → done R → done R') :
    wpFold (OpSpec.finderRun ν) (findBelow a child done)
        (fun z => z.1.elim 0 fun f => if done (foundSet f) then 1 else 0) =
      ∑ R : Finset (P.B a), (∏ b ∈ R, findProb ν child b) *
        (∏ b ∈ Rᶜ, (1 - findProb ν child b)) * if done R then ν a R else 0 := by
  have hcomm := pullback_finderRun_commutative ν child
  -- Below the first answer, the success reads the supply sampled for every answer.
  have hfirst : ∀ b₀ : P.B a,
      wpFold (OpSpec.finderRun ν) ((child b₀).bind fun r =>
          if r.1.isSome then
            FreeM.map (fun z => (some z.1, r.2 + z.2))
              (search child done (Function.update (fun _ => none) b₀ r.1)
                (Finset.univ.erase b₀))
          else FreeM.pure (none, r.2))
        (fun z => z.1.elim 0 fun f => if done (foundSet f) then 1 else 0) =
      wpFold (resultSpec ν child) (Supply.sample Finset.univ.toList)
        (fun s => if (resultAt s b₀).1.isSome ∧ done (foundIn s Finset.univ) then 1 else 0) := by
    intro b₀
    rw [wpFold_bind', Supply.wpFold_sample_of_mem hcomm (Finset.mem_toList.2
      (Finset.mem_univ b₀))]
    refine congrArg (wpFold (OpSpec.finderRun ν) (child b₀)) (funext fun r => ?_)
    by_cases hr : r.1.isSome = true
    · rw [wpFold_ite, ite_eq_left hr, wpFold_map']
      simp only [Option.elim]
      rw [wpFold_search_success ν child done hdone _ _ rfl _ (fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]),
        Supply.wpFold_sample_perm hcomm (toList_erase_perm _ b₀)]
      refine congrArg _ (funext fun s => ?_)
      have h0 : foundSet (fun _ => none : (b : P.B a) → Option (G b)) = ∅ := by
        ext; simp [foundSet]
      have h := foundSet_union_foundIn_cons (fun _ => none) (Finset.mem_univ b₀) rfl s r
      rw [h0, Finset.empty_union] at h
      simp only [resultAt_cons_self, hr, true_and, h]
    · rw [wpFold_ite, ite_eq_right hr]
      simp only [Option.elim, resultAt_cons_self, hr]
      exact (wpFold_const (fun b => pullback_finderRun_affine ν child b 0) _).symm
  erw [wpFold_liftBind]
  erw [OpSpec.finderRun_inl]
  simp only [hfirst]
  simp only [← wpFold_resultSpec_const_mul ν child]
  rw [← wpFold_resultSpec_finset_sum]
  have hsum : ∀ T : Finset (P.B a), (∑ i, ν a {i} * if i ∈ T ∧ done T then 1 else 0) =
      if done T then ν a T else 0 := by
    intro T
    by_cases hT : done T
    · simp only [hT, and_true, ite_true, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        sum_measure_singleton]
    · simp [hT]
  have hlaw := wpFold_sample_foundIn ν child Finset.univ.toList (Finset.nodup_toList _)
    fun T => if done T then ν a T else 0
  rw [Finset.toList_toFinset, Finset.powerset_univ] at hlaw
  refine Eq.trans ?_ (hlaw.trans (Finset.sum_congr rfl fun R _ => by
    rw [Finset.compl_eq_univ_sdiff]))
  refine congrArg _ (funext fun s => Eq.trans ?_ (hsum (foundIn s Finset.univ)))
  refine Finset.sum_congr rfl fun i _ => congrArg _ (if_congr ?_ rfl rfl)
  simp [foundIn]

omit [∀ a, DecidableEq (P.B a)] [∀ a, MeasurableSpace (P.B a)]
  [∀ a, MeasurableSingletonClass (P.B a)] [∀ a, IsProbabilityMeasure (ν a)] in
/-- The finder at a request finds the selected node exactly when the answers that found something
contain a marked set. -/
theorem isSome_bind_assembleWith (sel : S.Selector) {α : Type v} {F : α → Type uF} (a : P.A)
    (rest : P.B a → FreeM P α) (o : Option ((b : P.B a) → Option (Display.Selected S F (rest b))))
    [hdec : DecidablePred fun R : Finset (P.B a) => S.ContainsMarked a ↑R] :
    (if (o.bind (assembleWith S sel a rest)).isSome then (1 : ℝ≥0∞) else 0) =
      o.elim 0 fun f => if S.ContainsMarked a ↑(foundSet f) then 1 else 0 := by
  rcases o with _ | f
  · rfl
  · change (if (assembleWith S sel a rest f).isSome then (1 : ℝ≥0∞) else 0) =
      if S.ContainsMarked a ↑(foundSet f) then 1 else 0
    by_cases h : S.ContainsMarked a ↑(foundSet f)
    · rw [ite_eq_left h]
      unfold assembleWith
      dsimp only
      rw [dite_eq_left h]
      rfl
    · rw [ite_eq_right h]
      unfold assembleWith
      dsimp only
      rw [dite_eq_right h]
      rfl

omit [∀ a, DecidableEq (P.B a)] [∀ a, MeasurableSpace (P.B a)]
  [∀ a, MeasurableSingletonClass (P.B a)] [∀ a, IsProbabilityMeasure (ν a)] in
/-- The finder at a request finds the selected node exactly when the answers that found something
contain a marked set. -/
theorem isSome_bind_assemble {α : Type v} {F : α → Type uF} (a : P.A)
    (rest : P.B a → FreeM P α) (o : Option ((b : P.B a) → Option (Display.Selected S F (rest b))))
    [hdec : DecidablePred fun R : Finset (P.B a) => S.ContainsMarked a ↑R] :
    (if (o.bind (assemble S a rest)).isSome then (1 : ℝ≥0∞) else 0) =
      o.elim 0 fun f => if S.ContainsMarked a ↑(foundSet f) then 1 else 0 :=
  isSome_bind_assembleWith S (.classical S) a rest o

/-- **The finder succeeds with the finder's probability.** The finder of a program returns a
selected tree with the probability given by the fold of `PFunctor.OpSpec.finder S ν`. -/
theorem wpFold_findWith_success (sel : S.Selector) {α : Type v} {F : α → Type uF}
    (leaf : (x : α) → Option (F x)) :
    (t : FreeM P α) →
      wpFold (OpSpec.finderRun ν) (findWith S sel leaf t) (fun z => if z.1.isSome then 1 else 0) =
        wpFold (OpSpec.finder S ν) t fun x => if (leaf x).isSome then 1 else 0
  | .pure x => by
      rw [findWith]
      simp
  | .liftBind a rest => by
      rw [findWith, wpFold_map']
      refine (congrArg (wpFold (OpSpec.finderRun ν) _)
        (funext fun z : Option ((b : P.B a) → Option (Display.Selected S F (rest b))) × ℕ =>
          isSome_bind_assembleWith S sel a rest z.1 (hdec := sel.test a))).trans
        ((wpFold_findBelow_success ν (fun b => findWith S sel leaf (rest b))
          (fun R : Finset (P.B a) => S.ContainsMarked a ↑R) (hdec := sel.test a)
          fun R R' h hR => hR.mono (by exact_mod_cast h)).trans ?_)
      rw [wpFold_liftBind, OpSpec.finder_apply]
      refine Finset.sum_congr rfl fun R _ => ?_
      simp only [findProb, wpFold_findWith_success sel leaf (rest _)]
      congr 1
      by_cases h : S.ContainsMarked a ↑R <;> simp [h]

/-- The success bound specialized to classical selection. -/
theorem wpFold_find_success {α : Type v} {F : α → Type uF} (leaf : (x : α) → Option (F x)) :
    (t : FreeM P α) →
      wpFold (OpSpec.finderRun ν) (find S leaf t) (fun z => if z.1.isSome then 1 else 0) =
        wpFold (OpSpec.finder S ν) t fun x => if (leaf x).isSome then 1 else 0 :=
  wpFold_findWith_success S ν (.classical S) leaf

/-! ## The expected number of runs -/

/-- A function of the result at a listed answer, in a sampled supply, has the expectation of the
run below that answer. -/
theorem wpFold_sample_resultAt {l : List (P.B a)} {j : P.B a} (hj : j ∈ l)
    (f : Option (G j) × ℕ → ℝ≥0∞) :
    wpFold (resultSpec ν child) (Supply.sample l) (fun s => f (resultAt s j)) =
      wpFold (OpSpec.finderRun ν) (child j) f := by
  rw [Supply.wpFold_sample_of_mem (pullback_finderRun_commutative ν child) hj]
  refine congrArg (wpFold (OpSpec.finderRun ν) (child j)) (funext fun r => ?_)
  simp only [resultAt_cons_self]
  exact wpFold_const (fun b => pullback_finderRun_affine ν child b _) _

/-- **The search runs each answer with probability at most the remaining threshold over the
answers that compete with it.** For a threshold `k` on the number of answers that found
something, the expected number of runs of the search is at most the expectation, over a supply
sampled for `U`, of the runs below each answer `j` of `U` times the remaining threshold over one
more than the number of other answers of `U` that found something. -/
theorem wpFold_search_count_le (done : Finset (P.B a) → Prop) [DecidablePred done] (k : ℕ)
    (hdone : ∀ R, done R ↔ k ≤ R.card) :
    ∀ (n : ℕ) (U : Finset (P.B a)), U.card = n → ∀ found : (b : P.B a) → Option (G b),
      (∀ b ∈ U, found b = none) →
      wpFold (OpSpec.finderRun ν) (search child done found U) (fun z => (z.2 : ℝ≥0∞)) ≤
        wpFold (resultSpec ν child) (Supply.sample U.toList) (fun s => ∑ j ∈ U,
          ((resultAt s j).2 : ℝ≥0∞) * (((k - (foundSet found).card : ℕ) : ℝ≥0∞) /
            (((U.erase j).filter fun b => (resultAt s b).1.isSome).card + 1 : ℕ))) := by
  have hcomm := pullback_finderRun_commutative ν child
  intro n
  induction n with
  | zero =>
      intro U hU found _
      rw [Finset.card_eq_zero.1 hU, search, dite_eq_left (Or.inr (by simp))]
      exact (Nat.cast_zero (R := ℝ≥0∞)).trans_le zero_le
  | succ n ih =>
      intro U hU found hfound
      rw [search]
      by_cases hd : done (foundSet found)
      · rw [dite_eq_left (Or.inl hd)]
        exact (Nat.cast_zero (R := ℝ≥0∞)).trans_le zero_le
      have hne : U.Nonempty := Finset.card_pos.1 (by omega)
      have hr : 1 ≤ k - (foundSet found).card := by
        have := (hdone _).not.1 hd
        omega
      rw [dite_eq_right (by simp [hd, hne])]
      erw [wpFold_liftBind, OpSpec.finderRun_inr]
      -- One draw: the run below the drawn answer, then the search of the others.
      have hstep : ∀ b ∈ U, wpFold (OpSpec.finderRun ν) ((child b).bind fun r =>
          FreeM.map (fun z => (z.1, r.2 + z.2))
            (search child done (Function.update found b r.1) (U.erase b)))
          (fun z => (z.2 : ℝ≥0∞)) ≤
          wpFold (resultSpec ν child) (Supply.sample U.toList) (fun s =>
            ((resultAt s b).2 : ℝ≥0∞) + ∑ j ∈ U.erase b, ((resultAt s j).2 : ℝ≥0∞) *
              (((k - (foundSet found).card - if (resultAt s b).1.isSome then 1 else 0 : ℕ) :
                ℝ≥0∞) / ((((U.erase b).erase j).filter fun b =>
                  (resultAt s b).1.isSome).card + 1 : ℕ))) := by
        intro b hb
        rw [wpFold_bind', Supply.wpFold_sample_of_mem hcomm (Finset.mem_toList.2 hb)]
        refine wpFold_mono (OpSpec.finderRun_mono ν) (child b) fun r => ?_
        rw [wpFold_map', ← Supply.wpFold_sample_perm hcomm (toList_erase_perm U b)]
        simp only [resultAt_cons_self, Nat.cast_add]
        rw [wpFold_finderRun_const_add, wpFold_resultSpec_const_add]
        refine add_le_add le_rfl ((ih (U.erase b) (by rw [Finset.card_erase_of_mem hb, hU]; rfl)
          (Function.update found b r.1) (fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            exact hfound j (Finset.mem_of_mem_erase hj))).trans_eq ?_)
        refine congrArg _ (funext fun s => Finset.sum_congr rfl fun j hj => ?_)
        have hjb : j ≠ b := Finset.ne_of_mem_erase hj
        have hf : (((U.erase b).erase j).filter fun i => (resultAt (s.cons b r) i).1.isSome) =
            ((U.erase b).erase j).filter fun i => (resultAt s i).1.isSome :=
          Finset.filter_congr fun i hi => by
            rw [resultAt_cons_of_ne s r (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))]
        rw [resultAt_cons_of_ne s r hjb, card_foundSet_update found (hfound b hb), Nat.sub_add_eq,
          hf, Nat.cast_add, Nat.cast_one]
      calc ∑ b : U, (U.card : ℝ≥0∞)⁻¹ * wpFold (OpSpec.finderRun ν) ((child b.val).bind fun r =>
              FreeM.map (fun z => (z.1, r.2 + z.2))
                (search child done (Function.update found b.val r.1) (U.erase b.val)))
              (fun z => (z.2 : ℝ≥0∞))
          ≤ ∑ b : U, (U.card : ℝ≥0∞)⁻¹ * wpFold (resultSpec ν child) (Supply.sample U.toList)
              (fun s => ((resultAt s b.val).2 : ℝ≥0∞) + ∑ j ∈ U.erase b.val,
                ((resultAt s j).2 : ℝ≥0∞) * (((k - (foundSet found).card -
                  if (resultAt s b.val).1.isSome then 1 else 0 : ℕ) : ℝ≥0∞) /
                    ((((U.erase b.val).erase j).filter fun b =>
                      (resultAt s b).1.isSome).card + 1 : ℕ))) :=
            Finset.sum_le_sum fun b _ => mul_le_mul_right (hstep b.val b.property) _
        _ = wpFold (resultSpec ν child) (Supply.sample U.toList) (fun s => ∑ b ∈ U,
              (U.card : ℝ≥0∞)⁻¹ * (((resultAt s b).2 : ℝ≥0∞) + ∑ j ∈ U.erase b,
                ((resultAt s j).2 : ℝ≥0∞) * (((k - (foundSet found).card -
                  if (resultAt s b).1.isSome then 1 else 0 : ℕ) : ℝ≥0∞) /
                    ((((U.erase b).erase j).filter fun b =>
                      (resultAt s b).1.isSome).card + 1 : ℕ)))) := by
            rw [wpFold_resultSpec_finset_sum, ← Finset.sum_coe_sort U]
            simp only [wpFold_resultSpec_const_mul]
        _ ≤ _ := wpFold_mono (pullback_finderRun_mono ν child) _ fun s =>
            sum_search_step_le U (fun b => (resultAt s b).1.isSome = true)
              (fun j => ((resultAt s j).2 : ℝ≥0∞)) hr

/-- **The finder at one request runs at most `k` times the average below an answer.** Under
uniform answers and a threshold `k ≥ 1` on the number of answers that found something, the
expected number of runs of the finder at `a` is at most `k` times the expected number of runs
below an answer drawn by `ν a`. -/
theorem wpFold_findBelow_count_le (done : Finset (P.B a) → Prop) [hdec : DecidablePred done] {k : ℕ}
    (hk : 1 ≤ k) (hdone : ∀ R, done R ↔ k ≤ R.card)
    (hν : ∀ b, ν a {b} = (Fintype.card (P.B a) : ℝ≥0∞)⁻¹) :
    wpFold (OpSpec.finderRun ν) (findBelow a child done) (fun z => (z.2 : ℝ≥0∞)) ≤
      k * ∑ j, ν a {j} * wpFold (OpSpec.finderRun ν) (child j) (fun r => (r.2 : ℝ≥0∞)) := by
  have hcomm := pullback_finderRun_commutative ν child
  have h0 : foundSet (fun _ => none : (b : P.B a) → Option (G b)) = ∅ := by
    ext; simp [foundSet]
  -- Below the first answer, the runs read the supply sampled for every answer.
  have hfirst : ∀ b₀ : P.B a,
      wpFold (OpSpec.finderRun ν) ((child b₀).bind fun r =>
          if r.1.isSome then
            FreeM.map (fun z => (some z.1, r.2 + z.2))
              (search child done (Function.update (fun _ => none) b₀ r.1)
                (Finset.univ.erase b₀))
          else FreeM.pure (none, r.2))
        (fun z => (z.2 : ℝ≥0∞)) ≤
      wpFold (resultSpec ν child) (Supply.sample Finset.univ.toList) (fun s =>
        ((resultAt s b₀).2 : ℝ≥0∞) + if (resultAt s b₀).1.isSome then
          ∑ j ∈ Finset.univ.erase b₀, ((resultAt s j).2 : ℝ≥0∞) * (((k - 1 : ℕ) : ℝ≥0∞) /
            ((((Finset.univ.erase b₀).erase j).filter fun b =>
              (resultAt s b).1.isSome).card + 1 : ℕ))
        else 0) := by
    intro b₀
    rw [wpFold_bind', Supply.wpFold_sample_of_mem hcomm
      (Finset.mem_toList.2 (Finset.mem_univ b₀))]
    refine wpFold_mono (OpSpec.finderRun_mono ν) (child b₀) fun r => ?_
    rw [← Supply.wpFold_sample_perm hcomm (toList_erase_perm _ b₀)]
    simp only [resultAt_cons_self]
    rw [wpFold_resultSpec_const_add]
    by_cases hr : r.1.isSome = true
    · rw [wpFold_ite, ite_eq_left hr, wpFold_map']
      simp only [hr, ite_true, Nat.cast_add]
      rw [wpFold_finderRun_const_add]
      refine add_le_add le_rfl ((wpFold_search_count_le ν child done k hdone _ _ rfl _
        (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])).trans_eq ?_)
      refine congrArg _ (funext fun s => Finset.sum_congr rfl fun j hj => ?_)
      have hjb : j ≠ b₀ := Finset.ne_of_mem_erase hj
      have hf : (((Finset.univ.erase b₀).erase j).filter fun i =>
            (resultAt (s.cons b₀ r) i).1.isSome) =
          ((Finset.univ.erase b₀).erase j).filter fun i => (resultAt s i).1.isSome :=
        Finset.filter_congr fun i hi => by
          rw [resultAt_cons_of_ne s r (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))]
      rw [card_foundSet_update _ rfl, h0, ite_eq_left hr, resultAt_cons_of_ne s r hjb, hf,
        Finset.card_empty, Nat.cast_add, Nat.cast_one, zero_add]
    · rw [wpFold_ite, ite_eq_right hr]
      exact le_self_add
  erw [wpFold_liftBind, OpSpec.finderRun_inl]
  calc ∑ b, ν a {b} * wpFold (OpSpec.finderRun ν) ((child b).bind fun r =>
          if r.1.isSome then
            FreeM.map (fun z => (some z.1, r.2 + z.2))
              (search child done (Function.update (fun _ => none) b r.1)
                (Finset.univ.erase b))
          else FreeM.pure (none, r.2))
        (fun z => (z.2 : ℝ≥0∞))
      ≤ ∑ b, (Fintype.card (P.B a) : ℝ≥0∞)⁻¹ * wpFold (resultSpec ν child)
          (Supply.sample Finset.univ.toList) (fun s =>
            ((resultAt s b).2 : ℝ≥0∞) + if (resultAt s b).1.isSome then
              ∑ j ∈ Finset.univ.erase b, ((resultAt s j).2 : ℝ≥0∞) *
                (((k - 1 : ℕ) : ℝ≥0∞) / ((((Finset.univ.erase b).erase j).filter fun b =>
                  (resultAt s b).1.isSome).card + 1 : ℕ))
            else 0) :=
        Finset.sum_le_sum fun b _ => by rw [hν b]; exact mul_le_mul_right (hfirst b) _
    _ = wpFold (resultSpec ν child) (Supply.sample Finset.univ.toList) (fun s =>
          ∑ b, (Fintype.card (P.B a) : ℝ≥0∞)⁻¹ * (((resultAt s b).2 : ℝ≥0∞) +
            if (resultAt s b).1.isSome then
              ∑ j ∈ Finset.univ.erase b, ((resultAt s j).2 : ℝ≥0∞) *
                (((k - 1 : ℕ) : ℝ≥0∞) / ((((Finset.univ.erase b).erase j).filter fun b =>
                  (resultAt s b).1.isSome).card + 1 : ℕ))
            else 0)) := by
        rw [wpFold_resultSpec_finset_sum]
        simp only [wpFold_resultSpec_const_mul]
    _ ≤ wpFold (resultSpec ν child) (Supply.sample Finset.univ.toList) (fun s =>
          ∑ j, ((k : ℝ≥0∞) / Fintype.card (P.B a)) * ((resultAt s j).2 : ℝ≥0∞)) :=
        wpFold_mono (pullback_finderRun_mono ν child) _ fun s =>
          (sum_first_le (fun b => (resultAt s b).1.isSome = true)
            (fun j => ((resultAt s j).2 : ℝ≥0∞)) hk).trans_eq
            (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    _ = k * ∑ j, ν a {j} * wpFold (OpSpec.finderRun ν) (child j) (fun r => (r.2 : ℝ≥0∞)) := by
        rw [wpFold_resultSpec_finset_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [wpFold_resultSpec_const_mul, wpFold_sample_resultAt ν child
          (Finset.mem_toList.2 (Finset.mem_univ j)) (fun r => (r.2 : ℝ≥0∞)), hν j,
          ENNReal.div_eq_inv_mul, mul_assoc, mul_left_comm]

/-- **The expected number of runs of the finder.** For the display of sets of `k a` answers,
with `k a ≥ 1`, under uniform answers, the expected number of runs of the finder of a program is
at most the fold of the answer measures scaled by the thresholds: the expected product of the
thresholds along a path. -/
theorem wpFold_findWith_count_le (k : P.A → ℕ)
    (sel : (Display.subsetsOfCard k).Selector) (hk : ∀ a, 1 ≤ k a)
    (hν : ∀ a b, ν a {b} = (Fintype.card (P.B a) : ℝ≥0∞)⁻¹)
    {α : Type v} {F : α → Type uF} (leaf : (x : α) → Option (F x)) :
    (t : FreeM P α) →
      wpFold (OpSpec.finderRun ν) (findWith (Display.subsetsOfCard k) sel leaf t)
          (fun z => (z.2 : ℝ≥0∞)) ≤
        wpFold (OpSpec.lintegral fun a => (k a : ℝ≥0∞) • ν a) t fun _ => 1
  | .pure x => by
      rw [findWith]
      exact (Nat.cast_one (R := ℝ≥0∞)).le
  | .liftBind a rest => by
      rw [findWith, wpFold_map']
      refine (wpFold_findBelow_count_le ν
        (fun b => findWith (Display.subsetsOfCard k) sel leaf (rest b))
        (fun R : Finset (P.B a) => (Display.subsetsOfCard k).ContainsMarked a ↑R)
        (hdec := sel.test a) (hk a) (Display.containsMarked_subsetsOfCard_coe_iff k a)
        (hν a)).trans ?_
      rw [wpFold_liftBind, OpSpec.lintegral_apply, lintegral_smul_measure, lintegral_fintype,
        smul_eq_mul]
      refine mul_le_mul_right (Finset.sum_le_sum fun j _ => ?_) _
      rw [mul_comm]
      exact mul_le_mul_left (wpFold_findWith_count_le k sel hk hν leaf (rest j)) _

/-- The expected leaf bound specialized to classical selection. -/
theorem wpFold_find_count_le (k : P.A → ℕ) (hk : ∀ a, 1 ≤ k a)
    (hν : ∀ a b, ν a {b} = (Fintype.card (P.B a) : ℝ≥0∞)⁻¹)
    {α : Type v} {F : α → Type uF} (leaf : (x : α) → Option (F x)) :
    (t : FreeM P α) →
      wpFold (OpSpec.finderRun ν) (find (Display.subsetsOfCard k) leaf t)
          (fun z => (z.2 : ℝ≥0∞)) ≤
        wpFold (OpSpec.lintegral fun a => (k a : ℝ≥0∞) • ν a) t fun _ => 1 :=
  wpFold_findWith_count_le ν k (.classical _) hk hν leaf

/-- **Over rounds, the finder runs at most the product of the thresholds.** For the program that
asks each request of `l` in turn, the display of sets of `k a` answers with `k a ≥ 1`, and
uniform answers, the expected number of runs of the finder is at most the product of the
thresholds of the rounds. -/
theorem wpFold_findWith_sample_count_le [DecidableEq P.A] (k : P.A → ℕ)
    (sel : (Display.subsetsOfCard k).Selector) (hk : ∀ a, 1 ≤ k a)
    (hν : ∀ a b, ν a {b} = (Fintype.card (P.B a) : ℝ≥0∞)⁻¹) (l : List P.A)
    {F : Supply P → Type uF} (leaf : (s : Supply P) → Option (F s)) :
    wpFold (OpSpec.finderRun ν) (findWith (Display.subsetsOfCard k) sel leaf (Supply.sample l))
        (fun z => (z.2 : ℝ≥0∞)) ≤ (l.map fun a => (k a : ℝ≥0∞)).prod :=
  (wpFold_findWith_count_le ν k sel hk hν leaf _).trans_eq
    (wpFold_lintegral_smul_sample ν k l)

/-- The bound over a fixed list of requests with classical selection. -/
theorem wpFold_find_sample_count_le [DecidableEq P.A] (k : P.A → ℕ) (hk : ∀ a, 1 ≤ k a)
    (hν : ∀ a b, ν a {b} = (Fintype.card (P.B a) : ℝ≥0∞)⁻¹) (l : List P.A)
    {F : Supply P → Type uF} (leaf : (s : Supply P) → Option (F s)) :
    wpFold (OpSpec.finderRun ν) (find (Display.subsetsOfCard k) leaf (Supply.sample l))
        (fun z => (z.2 : ℝ≥0∞)) ≤ (l.map fun a => (k a : ℝ≥0∞)).prod :=
  wpFold_findWith_sample_count_le ν k (.classical _) hk hν l leaf

end Success

end FreeM

end PFunctor

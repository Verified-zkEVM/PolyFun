/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Supply
public import PolyFun.PFunctor.Free.Measure.Fork

/-!
# Sampling a supply first, or calling on demand

A program can receive its answers in two ways: it can call for each answer when it needs it, or a
supply of answers can be sampled first and the program run against it. `Supply.runOr` runs a
program against a supply and calls for an answer only once the supply has none left at a
position. `Supply.sample` samples a supply with one call for each entry of a list of positions.

The two ways agree under every specification whose calls commute and whose unused calls have no
effect (`OpSpec.Commutative`, `OpSpec.Affine`): `wpFold_sample_bind_runOr`. Answers that the
program never reads are integrated out, so the program needs no bound on its calls. The
integration spec of probability measures on countable answers is such a specification, and so
are the demonic and angelic specifications over nonempty answers. In the first, sampling a
supply first and running against it gives the output measure of the program
(`measureFold_sample_bind_runOr`).

The proof moves calls. A call commutes with a whole program under a commutative specification
(`apply_wpFold_comm`), and so does a program (`wpFold_comm`). A sampled supply is, up to that
exchange, its first answer at a position followed by the rest (`wpFold_sample_of_mem`), and the
order of the listed positions does not matter (`wpFold_sample_perm`).

A supply cut before answer `n` at `i` is then a sampled supply with fewer entries at `i`, and the
entries past the cut are fresh (`wpFold_sample_takeAt`). Two runs that share the cut supply are
two completions of a shared program (`FreeM.sq_wpFold_lintegral_le_completions`): one with the
entries past the cut, one with a single fresh answer at `i`. That gives the bound of the fork
against a cut supply (`forkAt`, `sq_measureFold_le_measureFold_forkAt`). It needs no premise
that a run reaches the cut: the cut is chosen in the supply, not in the run.

## Main definitions

* `PFunctor.OpSpec.Commutative`, `PFunctor.OpSpec.Affine`: two calls in either order give the
  same value; an unused call keeps a constant.
* `PFunctor.Supply.cons`: put an answer in front at one position.
* `PFunctor.Supply.sample`: sample a supply, one call for each listed position.
* `PFunctor.Supply.runOr`: run against a supply, calling once a position runs out.
* `PFunctor.Supply.forkAt`: a run against a sampled supply, and a rerun against the supply cut
  before answer `n` at `i` with one fresh answer there.

## Main statements

* `PFunctor.FreeM.wpFold_comm`: under a commutative specification, two programs commute.
* `PFunctor.Supply.wpFold_sample_bind_runOr`: sampling first and running against the supply is
  the program, under a commutative affine specification.
* `PFunctor.Supply.measureFold_sample_bind_runOr`: the same for output measures, over
  countable answers and probability measures.
* `PFunctor.Supply.runOr_eq_pure_of_run_eq_some`: where the run against the supply succeeds,
  `runOr` makes no call.
* `PFunctor.Supply.wpFold_sample_takeAt`: the answers past a cut are fresh.
* `PFunctor.Supply.sq_measureFold_le_measureFold_forkAt`: the fork against a cut supply.
-/

public section

open MeasureTheory
open scoped ENNReal

universe uA uB v w

namespace PFunctor

variable {P : PFunctor.{uA, uB}} {l : Type w}

/-! ## Commutative and affine specifications -/

namespace OpSpec

/-- The calls of `Φ` commute: two calls give the same value in either order. -/
@[expose] def Commutative (Φ : OpSpec P l) : Prop :=
  ∀ (a b : P.A) (k : P.B a → P.B b → l),
    (Φ a fun u => Φ b fun v => k u v) = Φ b fun v => Φ a fun u => k u v

/-- A call of `Φ` whose answer is unused has no effect: it keeps each constant. -/
@[expose] def Affine (Φ : OpSpec P l) : Prop :=
  ∀ (a : P.A) (t : l), (Φ a fun _ => t) = t

theorem demonic_commutative : (demonic P).Commutative :=
  fun _ _ _ => propext forall_comm

theorem angelic_commutative : (angelic P).Commutative :=
  fun _ _ _ => propext exists_comm

theorem demonic_affine [∀ a, Nonempty (P.B a)] : (demonic P).Affine :=
  fun _ _ => propext (forall_const _)

theorem angelic_affine [∀ a, Nonempty (P.B a)] : (angelic P).Affine :=
  fun _ _ => propext (exists_const _)

section Lintegral

variable [∀ a, MeasurableSpace (P.B a)]

/-- Probability measures make the integration spec affine. -/
theorem lintegral_affine (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsProbabilityMeasure (ν a)] :
    (OpSpec.lintegral ν).Affine :=
  fun a t => by simp [lintegral_const]

/-- Over countable answers with measurable singletons, the integration spec is commutative: an
integral over two answers is a double sum, and the sums exchange. -/
theorem lintegral_commutative [∀ a, Countable (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
    (ν : (a : P.A) → Measure (P.B a)) : (OpSpec.lintegral ν).Commutative := by
  intro a b k
  simp only [lintegral_apply, lintegral_countable', ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_right_comm _ _ _

end Lintegral

end OpSpec

/-! ## Calls and programs commute -/

namespace FreeM

variable {Φ : OpSpec P l} {α : Type v} {β : Type*}

/-- Under a commutative specification, a call commutes with a program. -/
theorem apply_wpFold_comm (hΦ : Φ.Commutative) (a : P.A) (x : FreeM P α)
    (k : P.B a → α → l) :
    (Φ a fun u => wpFold Φ x (k u)) = wpFold Φ x fun r => Φ a fun u => k u r := by
  induction x with
  | pure r => rfl
  | lift_bind b next ih =>
      exact (hΦ a b fun u v => wpFold Φ (next v) (k u)).trans (congrArg (Φ b) (funext ih))

/-- **Programs commute.** Under a commutative specification, running `x` and then `y` gives the
value of running `y` and then `x`. -/
theorem wpFold_comm (hΦ : Φ.Commutative) (x : FreeM P α) (y : FreeM P β) (k : α → β → l) :
    (wpFold Φ x fun r => wpFold Φ y (k r)) = wpFold Φ y fun s => wpFold Φ x fun r => k r s := by
  induction x with
  | pure r => rfl
  | lift_bind a next ih =>
      exact (congrArg (Φ a) (funext ih)).trans
        (apply_wpFold_comm hΦ a y fun u s => wpFold Φ (next u) fun r => k r s)

end FreeM

/-! ## Sampling a supply, and running against it -/

namespace Supply

/-- Appending supplies appends their answers at each position. -/
instance : Append (Supply P) := ⟨fun s t a => s a ++ t a⟩

@[simp] lemma append_apply (s t : Supply P) (a : P.A) : (s ++ t) a = s a ++ t a := rfl

@[simp] lemma empty_append (s : Supply P) : ∅ ++ s = s := rfl

variable [DecidableEq P.A] {α : Type v}

/-- The dependent motive a supply's answer lists live over. -/
private abbrev motive (P : PFunctor.{uA, uB}) : P.A → Type uB := fun a => List (P.B a)

/-- Put an answer in front of the answers at position `a`. -/
@[expose] def cons (s : Supply P) (a : P.A) (u : P.B a) : Supply P :=
  Function.update s a (u :: s a)

@[simp] lemma cons_apply_self (s : Supply P) (a : P.A) (u : P.B a) : s.cons a u a = u :: s a :=
  Function.update_self (β := motive P) a _ s

@[simp] lemma cons_apply_of_ne (s : Supply P) (a : P.A) (u : P.B a) {b : P.A} (hb : b ≠ a) :
    s.cons a u b = s b :=
  Function.update_of_ne (β := motive P) hb _ s

/-- Taking back the front answer at `a` undoes `cons`. -/
@[simp] lemma update_cons_self (s : Supply P) (a : P.A) (u : P.B a) :
    (s.cons a u).update a (s a) = s := by
  ext b
  by_cases hb : b = a
  · subst hb; simp
  · simp [hb]

/-- Answers put in front at two different positions do not interact. -/
lemma cons_cons_of_ne (s : Supply P) {a b : P.A} (h : a ≠ b) (u : P.B a) (v : P.B b) :
    (s.cons a u).cons b v = (s.cons b v).cons a u := by
  ext c
  by_cases hca : c = a
  · subst hca; simp [h]
  · by_cases hcb : c = b
    · subst hcb; simp [hca]
    · simp [hca, hcb]

/-- An answer put in front of an appended supply goes in front of its first part. -/
lemma cons_append (s t : Supply P) (a : P.A) (u : P.B a) : (s ++ t).cons a u = s.cons a u ++ t := by
  ext b
  by_cases hb : b = a
  · subst hb; simp
  · simp [hb]

/-- Where the first part has no answers, an answer put in front of the second part is in front of
the whole. -/
lemma append_cons_of_nil {s : Supply P} {a : P.A} (hs : s a = []) (t : Supply P) (u : P.B a) :
    s ++ t.cons a u = (s ++ t).cons a u := by
  ext b
  by_cases hb : b = a
  · subst hb; simp [hs]
  · simp [hb]

/-- Taking an answer from an appended supply takes it from the first part. -/
lemma update_append (s t : Supply P) (a : P.A) (us : List (P.B a)) :
    (s ++ t).update a (us ++ t a) = s.update a us ++ t := by
  ext b
  by_cases hb : b = a
  · subst hb; simp
  · simp [hb]

/-- Appending answers at one position appends the supply with those answers alone. -/
lemma addValues_eq_append (s : Supply P) {a : P.A} (u : P.B a) :
    s.addValues [u] = s ++ (∅ : Supply P).cons a u := by
  ext b
  by_cases hb : b = a
  · subst hb; simp
  · simp [hb]

/-- Sample a supply: one call for each listed position, its answer put in front there. -/
@[expose] def sample : List P.A → FreeM P (Supply P)
  | [] => FreeM.pure ∅
  | a :: positions => FreeM.liftBind a fun u => FreeM.map (fun s => s.cons a u) (sample positions)

/-- Run a program against a supply: each call at a position takes the next answer listed there,
and once that list is empty the call is made. The remaining supply is returned with the
result. -/
@[expose] def runOr : FreeM P α → Supply P → FreeM P (α × Supply P)
  | .pure x, s => FreeM.pure (x, s)
  | .liftBind a next, s =>
      match s a with
      | [] => FreeM.liftBind a fun u => runOr (next u) s
      | u :: us => runOr (next u) (s.update a us)

@[simp] lemma runOr_pure (x : α) (s : Supply P) :
    runOr (pure x : FreeM P α) s = pure (x, s) := rfl

lemma runOr_liftBind_of_nil {a : P.A} (next : P.B a → FreeM P α) {s : Supply P} (hs : s a = []) :
    runOr (FreeM.liftBind a next) s = FreeM.liftBind a fun u => runOr (next u) s := by
  rw [runOr, hs]

lemma runOr_liftBind_of_cons {a : P.A} (next : P.B a → FreeM P α) {s : Supply P} {u : P.B a}
    {us : List (P.B a)} (hs : s a = u :: us) :
    runOr (FreeM.liftBind a next) s = runOr (next u) (s.update a us) := by
  rw [runOr, hs]

/-- A call at `a` takes the answer put in front there. -/
lemma runOr_liftBind_cons (a : P.A) (next : P.B a → FreeM P α) (s : Supply P)
    (u : P.B a) : runOr (FreeM.liftBind a next) (s.cons a u) = runOr (next u) s := by
  rw [runOr_liftBind_of_cons next (cons_apply_self s a u), update_cons_self]

/-- Against the empty supply every call is made. -/
theorem wpFold_runOr_empty {Φ : OpSpec P l} (post : α → l) : ∀ x : FreeM P α,
    FreeM.wpFold Φ (runOr x ∅) (fun z => post z.1) = FreeM.wpFold Φ x post
  | .pure _ => rfl
  | .liftBind a next => by
      rw [runOr_liftBind_of_nil next rfl]
      exact congrArg (Φ a) (funext fun u => wpFold_runOr_empty post (next u))

/-- Where the run against the supply succeeds, running with calls as a fallback makes no call
and ends in the same place. -/
theorem runOr_eq_pure_of_run_eq_some : ∀ (x : FreeM P α) {s : Supply P} {r : α} {s' : Supply P},
    run x s = some (r, s') → runOr x s = FreeM.pure (r, s')
  | .pure y, s, r, s', h => by
      rw [show run (FreeM.pure y : FreeM P α) s = some (y, s) from rfl, Option.some.injEq] at h
      rw [← h]; rfl
  | .liftBind a next, s, r, s', h => by
      cases hs : s a with
      | nil => rw [run_liftBind_of_nil next hs] at h; simp at h
      | cons u us =>
          rw [run_liftBind_of_cons next hs] at h
          rw [runOr_liftBind_of_cons next hs]
          exact runOr_eq_pure_of_run_eq_some (next u) h

variable {Φ : OpSpec P l}

lemma wpFold_sample_cons (a : P.A) (positions : List P.A) (f : Supply P → l) :
    FreeM.wpFold Φ (sample (a :: positions)) f =
      Φ a fun u => FreeM.wpFold Φ (sample positions) fun s => f (s.cons a u) :=
  congrArg (Φ a) (funext fun _ => FreeM.wpFold_map' Φ _ (sample positions) f)

/-- A sampled supply has as many answers at each position as the position is listed. -/
theorem wpFold_sample_congr : ∀ {positions : List P.A} {f g : Supply P → l},
    (∀ s : Supply P, (∀ b, (s b).length = positions.count b) → f s = g s) →
      FreeM.wpFold Φ (sample positions) f = FreeM.wpFold Φ (sample positions) g
  | [], f, g, h => h ∅ fun _ => by simp
  | a :: positions, f, g, h => by
      rw [wpFold_sample_cons, wpFold_sample_cons]
      refine congrArg (Φ a) (funext fun u => wpFold_sample_congr fun s hs => h _ fun b => ?_)
      by_cases hba : b = a
      · subst hba; simp [hs]
      · simp [cons_apply_of_ne s a u hba, hs, Ne.symm hba]

/-- A sampled supply has no answers at positions that are not listed. -/
theorem wpFold_sample_congr_of_not_mem {positions : List P.A} {f g : Supply P → l}
    (h : ∀ s : Supply P, (∀ b, b ∉ positions → s b = []) → f s = g s) :
    FreeM.wpFold Φ (sample positions) f = FreeM.wpFold Φ (sample positions) g :=
  wpFold_sample_congr fun s hs => h s fun b hb =>
    List.eq_nil_of_length_eq_zero ((hs b).trans (List.count_eq_zero_of_not_mem hb))

/-- Sampling the entries of two lists in turn samples the appended supply. -/
theorem wpFold_sample_append : ∀ (positions positions' : List P.A) (f : Supply P → l),
    FreeM.wpFold Φ (sample (positions ++ positions')) f =
      FreeM.wpFold Φ (sample positions) fun s =>
        FreeM.wpFold Φ (sample positions') fun t => f (s ++ t)
  | [], _, _ => rfl
  | a :: positions, positions', f => by
      rw [List.cons_append, wpFold_sample_cons, wpFold_sample_cons]
      exact congrArg (Φ a) (funext fun u => (wpFold_sample_append positions positions' _).trans
        (congrArg (FreeM.wpFold Φ (sample positions)) (funext fun s =>
          congrArg (FreeM.wpFold Φ (sample positions')) (funext fun t => by
            rw [cons_append]))))

/-- Under a commutative specification, a sampled supply is its first answer at a listed position
followed by the supply sampled for the other entries. -/
theorem wpFold_sample_of_mem (hΦ : Φ.Commutative) {a : P.A} :
    ∀ {positions : List P.A}, a ∈ positions → ∀ f : Supply P → l,
      FreeM.wpFold Φ (sample positions) f =
        Φ a fun u => FreeM.wpFold Φ (sample (positions.erase a)) fun s => f (s.cons a u)
  | b :: positions, ha, f => by
      by_cases hba : b = a
      · subst hba
        rw [List.erase_cons_head, wpFold_sample_cons]
      · have ha' : a ∈ positions := (List.mem_cons.mp ha).resolve_left (Ne.symm hba)
        rw [List.erase_cons_tail (by simpa using hba), wpFold_sample_cons]
        refine (congrArg (Φ b) (funext fun v => wpFold_sample_of_mem hΦ ha' _)).trans
          ((hΦ a b _).symm.trans (congrArg (Φ a) (funext fun u => ?_)))
        refine (congrArg (Φ b) (funext fun v => ?_)).trans (wpFold_sample_cons b _ _).symm
        exact congrArg (FreeM.wpFold Φ (sample (positions.erase a)))
          (funext fun s => congrArg f (cons_cons_of_ne s (Ne.symm hba) u v))

/-- Under a commutative specification, the order of the listed positions does not matter. -/
theorem wpFold_sample_perm (hΦ : Φ.Commutative) : ∀ {positions positions' : List P.A},
    positions.Perm positions' → ∀ f : Supply P → l,
      FreeM.wpFold Φ (sample positions) f = FreeM.wpFold Φ (sample positions') f
  | positions, [], h, _ => by rw [List.perm_nil.mp h]
  | positions, a :: positions', h, f => by
      have ha : a ∈ positions := h.symm.subset List.mem_cons_self
      have h' : (positions.erase a).Perm positions' :=
        ((List.perm_cons_erase ha).symm.trans h).cons_inv
      rw [wpFold_sample_of_mem hΦ ha, wpFold_sample_cons]
      exact congrArg (Φ a) (funext fun u => wpFold_sample_perm hΦ h' _)

/-- **The answers past a cut are fresh.** Under a commutative specification, a sampled supply cut
before answer `n` at `i`, together with the whole supply, is a supply `T` sampled with at most
`n` entries at `i` together with `T` followed by fresh answers at `i` for the rest. -/
theorem wpFold_sample_takeAt (hΦ : Φ.Commutative) (positions : List P.A) (i : P.A) (n : ℕ)
    (f : Supply P → Supply P → l) :
    FreeM.wpFold Φ (sample positions) (fun s => f (s.takeAt i n) s) =
      FreeM.wpFold Φ (sample (positions.filter (fun b => b ≠ i) ++
          List.replicate (min n (positions.count i)) i)) fun t =>
        FreeM.wpFold Φ (sample (List.replicate (positions.count i - n) i)) fun r =>
          f t (t ++ r) := by
  have hperm : positions.Perm (positions.filter (fun b => b ≠ i) ++
      (List.replicate (min n (positions.count i)) i ++
        List.replicate (positions.count i - n) i)) := by
    rw [← List.replicate_add, show min n (positions.count i) + (positions.count i - n) =
      positions.count i by omega]
    refine (List.filter_append_perm (fun b => decide (b ≠ i)) positions).symm.trans ?_
    refine List.Perm.append_left _ (List.Perm.of_eq ?_)
    simpa using List.filter_eq (l := positions) i
  rw [wpFold_sample_perm hΦ hperm, ← List.append_assoc, wpFold_sample_append]
  refine wpFold_sample_congr fun t ht => wpFold_sample_congr fun r hr => ?_
  congr 1
  ext b
  by_cases hb : b = i
  · subst hb
    have hti : (t b).length = min n (positions.count b) := by
      rw [ht, List.count_append, List.count_eq_zero_of_not_mem (by simp),
        List.count_replicate_self, zero_add]
    have hrb : (r b).length = positions.count b - n := by rw [hr, List.count_replicate_self]
    have hnil : List.take (n - (t b).length) (r b) = [] := by
      rcases Nat.eq_zero_or_pos (n - (t b).length) with h0 | h0
      · rw [h0, List.take_zero]
      · rw [List.eq_nil_of_length_eq_zero (show (r b).length = 0 by omega), List.take_nil]
    simp only [takeAt_apply_self, append_apply, List.take_append,
      List.take_of_length_le (show (t b).length ≤ n by omega), hnil, List.append_nil]
  · have hr0 : r b = [] := List.eq_nil_of_length_eq_zero (by
      rw [hr, List.count_replicate, ite_eq_right (by simpa using Ne.symm hb)])
    simp [hb, hr0]

/-- **Sampled answers after a supply.** Under a commutative affine specification, running a
program against a supply followed by sampled answers gives the value of running it against the
supply alone, with calls once a position runs out. -/
theorem wpFold_sample_runOr_append (hc : Φ.Commutative) (ha : Φ.Affine) :
    ∀ (x : FreeM P α) (post : α → l) (base : Supply P) (positions : List P.A),
      FreeM.wpFold Φ (sample positions)
          (fun s => FreeM.wpFold Φ (runOr x (base ++ s)) fun z => post z.1) =
        FreeM.wpFold Φ (runOr x base) fun z => post z.1
  | .pure r, post, _, _ => FreeM.wpFold_const (fun a => ha a (post r)) _
  | .liftBind a next, post, base, positions => by
      cases hb : base a with
      | cons u us =>
          rw [runOr_liftBind_of_cons next hb]
          refine Eq.trans ?_
            (wpFold_sample_runOr_append hc ha (next u) post (base.update a us) positions)
          refine congrArg (FreeM.wpFold Φ (sample positions)) (funext fun s => ?_)
          rw [runOr_liftBind_of_cons next (show (base ++ s) a = u :: (us ++ s a) by simp [hb]),
            update_append]
      | nil =>
          rw [runOr_liftBind_of_nil next hb]
          by_cases hmem : a ∈ positions
          · rw [wpFold_sample_of_mem hc hmem]
            refine congrArg (Φ a) (funext fun u => Eq.trans ?_
              (wpFold_sample_runOr_append hc ha (next u) post base (positions.erase a)))
            exact congrArg (FreeM.wpFold Φ (sample (positions.erase a)))
              (funext fun s => by rw [append_cons_of_nil hb, runOr_liftBind_cons])
          · refine (wpFold_sample_congr_of_not_mem (g := fun s => Φ a fun u =>
              FreeM.wpFold Φ (runOr (next u) (base ++ s)) fun z => post z.1) fun s hs => ?_).trans
                ((FreeM.apply_wpFold_comm hc a (sample positions) fun u s =>
                  FreeM.wpFold Φ (runOr (next u) (base ++ s)) fun z => post z.1).symm.trans
                  (congrArg (Φ a) (funext fun u =>
                    wpFold_sample_runOr_append hc ha (next u) post base positions)))
            rw [runOr_liftBind_of_nil next (show (base ++ s) a = [] by simp [hb, hs a hmem])]
            rfl

/-- **Sampling first is calling on demand.** Under a commutative affine specification, sampling a
supply and running a program against it, with calls once a position runs out, gives the value
of the program. Answers the program does not read are integrated out, so no bound on its calls
is needed. -/
theorem wpFold_sample_runOr (hc : Φ.Commutative) (ha : Φ.Affine) (x : FreeM P α)
    (post : α → l) (positions : List P.A) :
    FreeM.wpFold Φ (sample positions) (fun s => FreeM.wpFold Φ (runOr x s) fun z => post z.1) =
      FreeM.wpFold Φ x post :=
  (wpFold_sample_runOr_append hc ha x post ∅ positions).trans (wpFold_runOr_empty post x)

/-- One sampled answer appended at a position does not change the value of a run. -/
theorem apply_wpFold_runOr_addValues (hc : Φ.Commutative) (ha : Φ.Affine) (x : FreeM P α)
    (post : α → l) (s : Supply P) (a : P.A) :
    (Φ a fun u => FreeM.wpFold Φ (runOr x (s.addValues [u])) fun z => post z.1) =
      FreeM.wpFold Φ (runOr x s) fun z => post z.1 := by
  refine Eq.trans ?_ (wpFold_sample_runOr_append hc ha x post s [a])
  exact congrArg (Φ a) (funext fun u => by rw [addValues_eq_append]; rfl)

/-- `wpFold_sample_runOr` as one program: sample, run, keep the result. -/
theorem wpFold_sample_bind_runOr (hc : Φ.Commutative) (ha : Φ.Affine) (positions : List P.A)
    (x : FreeM P α) (post : α → l) :
    FreeM.wpFold Φ ((sample positions).bind fun s => FreeM.map Prod.fst (runOr x s)) post =
      FreeM.wpFold Φ x post := by
  rw [FreeM.wpFold_bind']
  exact (congrArg (FreeM.wpFold Φ (sample positions)) (funext fun s =>
    FreeM.wpFold_map' Φ Prod.fst (runOr x s) post)).trans
      (wpFold_sample_runOr hc ha x post positions)

/-- **Output measures.** Over countable answers with measurable singletons and probability
answer measures, sampling a supply first and running against it gives the output measure of
the program. -/
theorem measureFold_sample_bind_runOr [∀ a, MeasurableSpace (P.B a)]
    [∀ a, Countable (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
    (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsProbabilityMeasure (ν a)] [MeasurableSpace α]
    (positions : List P.A) (x : FreeM P α) :
    FreeM.measureFold ν ((sample positions).bind fun s => FreeM.map Prod.fst (runOr x s)) =
      FreeM.measureFold ν x := by
  ext S hS
  rw [FreeM.measureFold_apply_eq_wpFold ν _ hS, FreeM.measureFold_apply_eq_wpFold ν _ hS]
  exact wpFold_sample_bind_runOr (OpSpec.lintegral_commutative ν) (OpSpec.lintegral_affine ν)
    positions x _

/-- **Output measures after a supply.** Over countable answers with measurable singletons and
probability answer measures, running against a supply followed by sampled answers has the output
measure of running against the supply alone. -/
theorem measureFold_sample_bind_runOr_append [∀ a, MeasurableSpace (P.B a)]
    [∀ a, Countable (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
    (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsProbabilityMeasure (ν a)] [MeasurableSpace α]
    (base : Supply P) (positions : List P.A) (x : FreeM P α) :
    FreeM.measureFold ν
        ((sample positions).bind fun s => FreeM.map Prod.fst (runOr x (base ++ s))) =
      FreeM.measureFold ν (FreeM.map Prod.fst (runOr x base)) := by
  ext S hS
  rw [FreeM.measureFold_apply_eq_wpFold ν _ hS, FreeM.measureFold_apply_eq_wpFold ν _ hS,
    FreeM.wpFold_bind', FreeM.wpFold_map']
  exact (congrArg (FreeM.wpFold _ (sample positions)) (funext fun s =>
    FreeM.wpFold_map' _ Prod.fst _ _)).trans (wpFold_sample_runOr_append
      (OpSpec.lintegral_commutative ν) (OpSpec.lintegral_affine ν) x _ base positions)

/-! ## Two runs on a shared supply -/

/-- **Two runs on a shared supply.** Over countable answers and probability measures, the square of
the integral of `f` over a program is at most the integral of the product of `f` at the outputs
of two runs that share a sampled supply and make independent calls once it runs out. -/
theorem sq_wpFold_lintegral_le_sample_runOr_twice [∀ a, MeasurableSpace (P.B a)]
    [∀ a, Countable (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
    (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsProbabilityMeasure (ν a)]
    (positions : List P.A) (x : FreeM P α) (f : α → ℝ≥0∞) :
    FreeM.wpFold (OpSpec.lintegral ν) x f ^ 2 ≤
      FreeM.wpFold (OpSpec.lintegral ν) (sample positions) fun s =>
        FreeM.wpFold (OpSpec.lintegral ν) (runOr x s) fun z₁ =>
          FreeM.wpFold (OpSpec.lintegral ν) (runOr x s) fun z₂ => f z₁.1 * f z₂.1 := by
  rw [← wpFold_sample_runOr (OpSpec.lintegral_commutative ν) (OpSpec.lintegral_affine ν) x f
    positions]
  exact FreeM.sq_wpFold_lintegral_le_completions ν (sample positions) (runOr x) (runOr x)
    (fun _ z => f z.1) (fun _ z => f z.1) _ (fun _ => rfl) (fun _ => rfl)

/-- **The fork against a cut supply.** Over countable answers and probability measures, the
square of the integral of `f` over a program is at most the integral, over a sampled supply `s`,
of the product of `f` at the outputs of two runs: one against `s`, and one against `s` cut before
answer `n` at `i` with one fresh answer appended there. Both runs call once a position runs out.

The cut supply is shared, and the answers past the cut are fresh in both runs
(`wpFold_sample_takeAt`), so this is `FreeM.sq_wpFold_lintegral_le_completions` over the cut
supply. -/
theorem sq_wpFold_lintegral_le_sample_takeAt_addValues [∀ a, MeasurableSpace (P.B a)]
    [∀ a, Countable (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
    (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsProbabilityMeasure (ν a)]
    (positions : List P.A) (x : FreeM P α) (i : P.A) (n : ℕ) (f : α → ℝ≥0∞) :
    FreeM.wpFold (OpSpec.lintegral ν) x f ^ 2 ≤
      FreeM.wpFold (OpSpec.lintegral ν) (sample positions) fun s =>
        FreeM.wpFold (OpSpec.lintegral ν) (runOr x s) fun z₁ =>
          ∫⁻ u, FreeM.wpFold (OpSpec.lintegral ν) (runOr x ((s.takeAt i n).addValues [u]))
            (fun z₂ => f z₁.1 * f z₂.1) ∂ν i := by
  have hc := OpSpec.lintegral_commutative ν
  have ha := OpSpec.lintegral_affine ν
  let V : Supply P → ℝ≥0∞ := fun s =>
    FreeM.wpFold (OpSpec.lintegral ν) (runOr x s) fun z => f z.1
  let ps₁ := positions.filter (fun b => b ≠ i) ++ List.replicate (min n (positions.count i)) i
  let ps₂ := List.replicate (positions.count i - n) i
  have hfresh : ∀ t : Supply P,
      FreeM.wpFold (OpSpec.lintegral ν) (sample ps₂) (fun r => V (t ++ r)) = V t :=
    fun t => wpFold_sample_runOr_append hc ha x f t ps₂
  have hval : FreeM.wpFold (OpSpec.lintegral ν) (sample ps₁) V =
      FreeM.wpFold (OpSpec.lintegral ν) x f :=
    calc FreeM.wpFold (OpSpec.lintegral ν) (sample ps₁) V
        = FreeM.wpFold (OpSpec.lintegral ν) (sample ps₁) fun t =>
            FreeM.wpFold (OpSpec.lintegral ν) (sample ps₂) fun r => V (t ++ r) :=
          congrArg (FreeM.wpFold _ _) (funext fun t => (hfresh t).symm)
      _ = FreeM.wpFold (OpSpec.lintegral ν) (sample positions) V :=
          (wpFold_sample_takeAt hc positions i n fun _ s => V s).symm
      _ = FreeM.wpFold (OpSpec.lintegral ν) x f := wpFold_sample_runOr hc ha x f positions
  -- The first run completes the cut supply with fresh answers past the cut, the second with one.
  let first : Supply P → FreeM P (α × Supply P) := fun t =>
    (sample ps₂).bind fun r => runOr x (t ++ r)
  let second : Supply P → FreeM P (α × Supply P) := fun t =>
    FreeM.liftBind i fun u => runOr x (t.addValues [u])
  rw [← hval]
  refine (FreeM.sq_wpFold_lintegral_le_completions ν (sample ps₁) first second
    (fun _ z => f z.1) (fun _ z => f z.1) V (fun t => (FreeM.wpFold_bind' _ _ _ _).trans (hfresh t))
    (fun t => apply_wpFold_runOr_addValues hc ha x f t i)).trans (le_of_eq ?_)
  refine (congrArg (FreeM.wpFold _ _) (funext fun t => FreeM.wpFold_bind' _ _ _ _)).trans ?_
  exact (wpFold_sample_takeAt hc positions i n fun t s =>
    FreeM.wpFold (OpSpec.lintegral ν) (runOr x s) fun z₁ =>
      ∫⁻ u, FreeM.wpFold (OpSpec.lintegral ν) (runOr x (t.addValues [u]))
        (fun z₂ => f z₁.1 * f z₂.1) ∂ν i).symm

/-- Two runs of a program against a sampled supply: the first against the supply, the second
against the supply cut before answer `n` at `i`, with one fresh answer appended there. -/
@[expose] def forkAt (positions : List P.A) (x : FreeM P α) (i : P.A) (n : ℕ) :
    FreeM P (α × α) :=
  (sample positions).bind fun s => (FreeM.map Prod.fst (runOr x s)).bind fun a =>
    FreeM.liftBind i fun u =>
      (FreeM.map Prod.fst (runOr x ((s.takeAt i n).addValues [u]))).bind fun b =>
        FreeM.pure (a, b)

/-- **The fork against a cut supply, as measures.** Over countable answers and probability
measures, the square of the mass a program puts on a measurable set is at most the mass that
`forkAt` puts on pairs of outputs in that set. -/
theorem sq_measureFold_le_measureFold_forkAt [∀ a, MeasurableSpace (P.B a)]
    [∀ a, Countable (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
    (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsProbabilityMeasure (ν a)] [MeasurableSpace α]
    (positions : List P.A) (x : FreeM P α) (i : P.A) (n : ℕ) {S : Set α}
    (hS : MeasurableSet S) :
    FreeM.measureFold ν x S ^ 2 ≤ FreeM.measureFold ν (forkAt positions x i n) (S ×ˢ S) := by
  rw [FreeM.measureFold_apply_eq_wpFold ν x hS,
    FreeM.measureFold_apply_eq_wpFold ν _ (hS.prod hS)]
  refine (sq_wpFold_lintegral_le_sample_takeAt_addValues ν positions x i n
    (S.indicator 1)).trans (le_of_eq ?_)
  rw [forkAt, FreeM.wpFold_bind']
  refine congrArg (FreeM.wpFold _ _) (funext fun s => ?_)
  rw [FreeM.wpFold_bind', FreeM.wpFold_map']
  refine congrArg (FreeM.wpFold _ _) (funext fun z₁ => ?_)
  rw [FreeM.wpFold_liftBind]
  refine congrArg (fun k => ∫⁻ u, k u ∂ν i) (funext fun u => ?_)
  rw [FreeM.wpFold_bind', FreeM.wpFold_map']
  refine congrArg (FreeM.wpFold _ _) (funext fun z₂ => ?_)
  by_cases h₁ : z₁.1 ∈ S <;> by_cases h₂ : z₂.1 ∈ S <;>
    simp [FreeM.wpFold_pure, Set.indicator, h₁, h₂]

end Supply

end PFunctor

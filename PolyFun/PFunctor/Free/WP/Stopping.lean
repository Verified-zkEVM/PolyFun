/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cursor.Stopping
public import PolyFun.PFunctor.Free.WP

/-!
# The fold of a specification at a stopping rule

The fold `PFunctor.FreeM.wpFold Φ` of a program splits at a stopping rule: it is the fold to the
stopping point of the fold of what is left. This file states that, and the folds of the programs
of `PolyFun/PFunctor/Free/Cursor/Stopping.lean`, for every specification `Φ`.

`PFunctor.FreeM.takeUntil` returns a cursor at which the rule holds, or a cursor whose residual
program has finished. `wpFold_takeUntil_mono` is that fact for folds: two postconditions that
are ordered at such cursors have ordered folds.

## Main statements

* `PFunctor.FreeM.wpFold_withPath_output`: a postcondition on the output of a path folds over
  the paths as it folds over the program.
* `PFunctor.FreeM.wpFold_takeUntil_residual`: the fold of a program is the fold to the stopping
  point of the fold of what is left.
* `PFunctor.FreeM.wpFold_withPath_cut`: the fold over the cut paths is the fold to the stopping
  point of the fold over the paths of what is left.
* `PFunctor.FreeM.wpFold_takeUntil_mono`: postconditions ordered at stopping points have ordered
  folds.
* `PFunctor.FreeM.wpFold_forkUntil`, `PFunctor.FreeM.wpFold_forkBy`: the folds of the two fork
  programs.
* `PFunctor.FreeM.mem_support_takeUntil_iff`: the cursors at which a run to a rule can end.
* `PFunctor.FreeM.some_mem_support_forkBy_iff`: the possible outputs of the fork at a rule chosen
  from the output.
-/

public section

universe uA uB v w w'

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {α : Type v} {l : Type w}

/-- A postcondition on the output of a path folds over the paths of a program as it folds over
the program. -/
theorem wpFold_withPath_output (Φ : OpSpec P l) (program : FreeM P α) (post : α → l) :
    wpFold Φ (withPath program) (fun path => post (output program path)) =
      wpFold Φ program post :=
  (wpFold_map' Φ (output program) (withPath program) post).symm.trans
    (congrArg (wpFold Φ · post) (map_output_withPath program))

/-- The fold of a program is the fold to the stopping point of the fold of what is left. -/
theorem wpFold_takeUntil_residual (Φ : OpSpec P l) (program : FreeM P α)
    (stop : Cursor program → Bool) (post : α → l) :
    wpFold Φ (takeUntil program stop) (fun cursor => wpFold Φ cursor.residual post) =
      wpFold Φ program post := by
  rw [← wpFold_bind', takeUntil_bind_residual]

/-- The fold over the paths of a program of a postcondition on the cut path is the fold to the
stopping point of the fold over the paths of what is left. -/
theorem wpFold_withPath_cut (Φ : OpSpec P l) (program : FreeM P α)
    (stop : Cursor program → Bool) (post : Path.Pointed program → l) :
    wpFold Φ (withPath program) (fun path => post (Path.cut program stop path)) =
      wpFold Φ (takeUntil program stop) fun cursor =>
        wpFold Φ (withPath cursor.residual) fun rest => post ⟨cursor, rest⟩ := by
  have h := congrArg (fun x => wpFold Φ x id)
    (withPath_bind_cut program stop fun pointed => (pure (post pointed) : FreeM P l))
  simpa only [wpFold_bind', wpFold_pure, id] using h

/-- The run to a stopping point returns a cursor at which the rule holds, or a cursor whose
residual program has finished. So two postconditions that are ordered at such cursors have
ordered folds, for a monotone specification. -/
theorem wpFold_takeUntil_mono [Preorder l] {Φ : OpSpec P l} (hΦ : Φ.Monotone) :
    (program : FreeM P α) → (stop : Cursor program → Bool) → (f g : Cursor program → l) →
    (∀ cursor, stop cursor = true ∨ head? cursor.residual = none → f cursor ≤ g cursor) →
    wpFold Φ (takeUntil program stop) f ≤ wpFold Φ (takeUntil program stop) g
  | .pure x, _, _, _, h => h (Cursor.root (FreeM.pure x)) (Or.inr rfl)
  | .liftBind a next, stop, f, g, h => by
    cases hstop : stop (Cursor.root (FreeM.liftBind a next))
    · rw [takeUntil_liftBind_of_not_stop hstop]
      refine hΦ a fun answer => ?_
      rw [wpFold_map', wpFold_map']
      exact wpFold_takeUntil_mono hΦ (next answer) _ _ _ fun cursor hc =>
        h (Cursor.down answer cursor) hc
    · rw [takeUntil_liftBind_of_stop hstop]
      exact h _ (Or.inl hstop)

/-- The fold of a second run of what is left after a pointed path. -/
theorem wpFold_rerun (Φ : OpSpec P l) {program : FreeM P α} (pointed : Path.Pointed program)
    (post : Path.Forked program → l) :
    wpFold Φ pointed.rerun post =
      wpFold Φ (withPath pointed.1.residual) fun second =>
        post ⟨pointed.1, pointed.2, second⟩ :=
  wpFold_map' Φ _ _ post

/-- The fold of a fork at a stopping rule: the fold to the stopping point of the fold over two
runs of what is left. -/
theorem wpFold_forkUntil (Φ : OpSpec P l) (program : FreeM P α) (stop : Cursor program → Bool)
    (post : Path.Forked program → l) :
    wpFold Φ (forkUntil program stop) post =
      wpFold Φ (takeUntil program stop) fun cursor =>
        wpFold Φ (withPath cursor.residual) fun first =>
          wpFold Φ (withPath cursor.residual) fun second => post ⟨cursor, first, second⟩ := by
  rw [forkUntil, wpFold_bind']
  refine congrArg (wpFold Φ _) (funext fun cursor => ?_)
  rw [wpFold_bind']
  exact congrArg (wpFold Φ _) (funext fun first => wpFold_map' Φ _ _ post)

/-- The fold of a fork at a rule chosen from the output: the fold over the paths of the program
of the fold of the second run. -/
theorem wpFold_forkBy {ι : Type w'} (Φ : OpSpec P l) (program : FreeM P α)
    (choose : α → Option ι) (stop : ι → Cursor program → Bool)
    (post : Option (ι × Path.Forked program) → l) :
    wpFold Φ (forkBy program choose stop) post =
      wpFold Φ (withPath program) fun path =>
        (choose (output program path)).elim (post none) fun i =>
          wpFold Φ (Path.cut program (stop i) path).rerun fun forked =>
            post (some (i, forked)) := by
  rw [forkBy, wpFold_bind']
  refine congrArg (wpFold Φ _) (funext fun path => ?_)
  cases choose (output program path) with
  | none => rfl
  | some i => exact wpFold_map' Φ _ _ post

/-! ## Possible stopping points -/

/-- The cursors at which a run to the rule `stop` can end. The rule holds there or the residual
program has finished, and the rule holds at no earlier cursor on the way. -/
theorem mem_support_takeUntil_iff : {x : FreeM P α} → {stop : Cursor x → Bool} → {c : Cursor x} →
    (c ∈ MonadAttach.support (takeUntil x stop) ↔
      (stop c = true ∨ head? c.residual = none) ∧
        ∀ (d : Cursor x) (e : Cursor d.residual), d.comp e = c → stop d = true → d = c)
  | .pure r, stop, c => by
    revert c
    refine Cursor.forall_pure_iff.2 ⟨fun _ => ⟨Or.inr rfl, ?_⟩, fun _ => canReturn_pure_iff.2 rfl⟩
    exact Cursor.forall_pure_iff.2 fun _ _ _ => rfl
  | .liftBind a next, stop, c => by
    revert c
    cases hs : stop (Cursor.root (FreeM.liftBind a next))
    · rw [takeUntil_liftBind_of_not_stop hs]
      refine Cursor.forall_liftBind_iff.2 ⟨iff_of_false (fun h => ?_) fun h => ?_, fun b c => ?_⟩
      · obtain ⟨b, hb⟩ := mem_support_liftBind.1 h
        obtain ⟨d, -, hd⟩ := (MonadAttach.canReturn_map_iff (m := FreeM P)
          (g := Cursor.down (next := next) b)).1 hb
        exact absurd (congrArg Cursor.length hd) (Nat.succ_ne_zero _)
      · exact h.1.elim (fun h => Bool.false_ne_true (hs.symm.trans h)) (Option.some_ne_none _)
      · have hmem : Cursor.down b c ∈ MonadAttach.support (FreeM.liftBind a fun b =>
              FreeM.map (Cursor.down b) (takeUntil (next b) fun c => stop (Cursor.down b c))) ↔
            c ∈ MonadAttach.support (takeUntil (next b) fun c => stop (Cursor.down b c)) := by
          refine mem_support_liftBind.trans ⟨fun ⟨b', hb'⟩ => ?_, fun h => ⟨b, ?_⟩⟩
          · obtain ⟨d, hd, hdc⟩ := (MonadAttach.canReturn_map_iff (m := FreeM P)
              (g := Cursor.down (next := next) b')).1 hb'
            obtain rfl : b' = b := not_not.1 fun h => Cursor.down_ne_down h d c hdc
            exact Cursor.down_injective b' hdc ▸ hd
          · exact (MonadAttach.canReturn_map_iff (m := FreeM P)
              (g := Cursor.down (next := next) b)).2 ⟨c, h, rfl⟩
        rw [hmem, mem_support_takeUntil_iff]
        refine and_congr Iff.rfl ⟨fun h => Cursor.forall_liftBind_iff.2 ⟨fun _ _ hd =>
          absurd (hs.symm.trans hd) Bool.false_ne_true, fun b' d e hde hd => ?_⟩,
          fun h d e hde hd => Cursor.down_injective b
            (h (Cursor.down b d) e (congrArg (Cursor.down b) hde) hd)⟩
        replace hde : Cursor.down b' (d.comp e) = Cursor.down b c := hde
        obtain rfl : b' = b := not_not.1 fun h => Cursor.down_ne_down h _ c hde
        exact congrArg _ (h d e (Cursor.down_injective b' hde) hd)
    · rw [takeUntil_liftBind_of_stop hs]
      refine fun {c} => canReturn_pure_iff.trans ⟨?_, fun h => (h.2 _ c rfl hs).symm⟩
      rintro rfl
      exact ⟨Or.inl hs, fun d e hde _ => Cursor.eq_root_of_comp_eq_root hde⟩

/-! ## Possible outputs of a fork -/

/-- The possible outputs of the fork at a rule chosen from the output. The first path chooses the
rule, and the fork shares the prefix at which that path is cut. -/
theorem some_mem_support_forkBy_iff {ι : Type w} (program : FreeM P α) (choose : α → Option ι)
    (stop : ι → Cursor program → Bool) (i : ι) (forked : Path.Forked program) :
    some (i, forked) ∈ MonadAttach.support (forkBy program choose stop) ↔
      choose (output program forked.fst) = some i ∧
        Path.cut program (stop i) forked.fst = ⟨forked.1, forked.2.1⟩ := by
  rw [forkBy, support_bind]
  simp only [support_withPath, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion]
  constructor
  · rintro ⟨path, hpath⟩
    cases hc : choose (output program path) with
    | none =>
      simp only [hc] at hpath
      cases hpath
    | some j =>
      simp only [hc, support_map, Path.Pointed.rerun, Set.mem_image, support_withPath,
        Set.mem_univ, true_and, exists_exists_eq_and] at hpath
      obtain ⟨second, hEq⟩ := hpath
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
      have hfst : Path.Forked.fst (⟨(Path.cut program (stop j) path).1,
          (Path.cut program (stop j) path).2, second⟩ : Path.Forked program) = path :=
        Path.toPath_cut program (stop j) path
      rw [hfst]
      exact ⟨hc, rfl⟩
  · rintro ⟨hc, hcut⟩
    refine ⟨forked.fst, ?_⟩
    simp only [hc, support_map, Path.Pointed.rerun, Set.mem_image, support_withPath,
      Set.mem_univ, true_and, exists_exists_eq_and]
    rw [hcut]
    exact ⟨forked.2.2, rfl⟩

end PFunctor.FreeM

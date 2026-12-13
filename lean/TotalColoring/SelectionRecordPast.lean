import TotalColoring.SelectionRecordExchange

/-!
# Earlier selections and current trials

The first i selections depend only on trial and thinning bits with
indices below i. Survival can additionally inspect trial bits at i.
This gives exact factorizations for attempts and selections.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P : Type*} {R : ℕ}

private theorem read_splice (x y : Fin R → Bool) {i t : ℕ} (hi : i < t) :
    (∃ j : Fin R, j.val = i ∧ front t x y j = true) ↔
      (∃ j : Fin R, j.val = i ∧ x j = true) := by
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  simp [front, show j.val < t by omega]

private theorem read_at (x : Fin R → Bool) (i : Fin R) :
    (∃ j : Fin R, j.val = i.val ∧ x j = true) ↔ x i = true := by
  constructor
  · rintro ⟨j, hj, hx⟩
    rwa [← Fin.ext hj]
  · exact fun h => ⟨i, rfl, h⟩

namespace Tests

variable [DecidableEq P] (T : Tests P)

theorem splice_attempt (x y : Run P R) {t u i : ℕ} (ht : i < t)
    (hprev : (T.schedule R R).selected i (splice t u x y) = (T.schedule R R).selected i x)
    (p : P) :
    let S := T.schedule R R
    S.attempt (S.selected i) i (splice t u x y) p ↔ S.attempt (S.selected i) i x p := by
  dsimp only [Schedule.attempt]
  rw [hprev]
  exact and_congr (and_congr Iff.rfl (read_splice _ _ ht)) Iff.rfl

theorem splice_selected (x y : Run P R) {t u i : ℕ} (ht : i ≤ t) (hu : i ≤ u) :
    (T.schedule R R).selected i (splice t u x y) = (T.schedule R R).selected i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have prev := ih (by omega) (by omega)
    have ha := T.splice_attempt x y (show i < t from ht) prev
    funext p
    rw [Schedule.selected, Schedule.selected]
    apply propext
    refine or_congr (by rw [prev]) (and_congr (ha p) (and_congr ?_ ?_))
    · exact read_splice _ _ (show i < u from hu)
    · exact forall_congr' fun q => forall_congr' fun _ => not_congr (ha q)

theorem vacant_past (i : ℕ) (U : Finset P) :
    Past (P := P) (R := R) i i ((T.schedule R R).vacant i U) := by
  intro x y
  unfold Schedule.vacant
  rw [T.splice_selected x y le_rfl le_rfl]

theorem survived_past (i : ℕ) (p : P) :
    Past (P := P) (R := R) (i + 1) i (fun x => T.survived R i x p) := by
  intro x y
  have ha := T.splice_attempt x y (Nat.lt_succ_self i)
    (T.splice_selected x y (Nat.le_succ i) le_rfl)
  exact and_congr (ha p) (forall_congr' fun q => forall_congr' fun _ => not_congr (ha q))

theorem trial_at (i : Fin R) (p : P) (x : Run P R) :
    (T.schedule R R).trial i.val p (x p) ↔ (x p).1 i = true :=
  (and_congr Iff.rfl (read_at _ i)).trans (and_iff_right i.isLt)

theorem coin_at (i : Fin R) (p : P) (x : Run P R) :
    (T.schedule R R).coin i.val p (x p) ↔ (x p).2 i = true :=
  read_at _ i

variable [Fintype P] (B : BitTable P R)

/-- An attempt needs the previous vacancy and a fresh trial. -/
theorem attempt_prob (i : Fin R) (p : P) :
    let S := T.schedule R R
    B.source.law.prob (fun x => S.attempt (S.selected i.val) i.val x p) =
      B.source.law.prob (S.vacant i.val (T.tested p)) * B.rate p i := by
  let S := T.schedule R R
  let F (x : Run P R) := (x p).1 i = true
  have hf : Future i.val i.val F := by
    intro x y
    simp [F, splice, front]
  have he : (fun x => S.attempt (S.selected i.val) i.val x p) =
      (fun x => S.vacant i.val (T.tested p) x ∧ F x) := by
    funext x
    exact propext ((and_congr (T.trial_at i p x) Iff.rfl).trans and_comm)
  have hr : B.source.law.prob F = B.rate p i :=
    (B.one_record p (fun a => a.1 i = true)).trans (B.record_trial p i)
  dsimp only
  rw [he, B.fresh_independent (T.vacant_past i.val (T.tested p)) hf, hr]

/-- Selection needs survival and an independent thinning coin. -/
theorem accepted_prob (i : Fin R) (p : P) :
    B.source.law.prob (fun x => T.accepted R i.val x p) =
      B.source.law.prob (fun x => T.survived R i.val x p) * B.keep p i := by
  let F (x : Run P R) := (x p).2 i = true
  have hf : Future (i.val + 1) i.val F := by
    intro x y
    simp [F, splice, front]
  have he : (fun x : Run P R => T.accepted R i.val x p) =
      (fun x => T.survived R i.val x p ∧ F x) := by
    funext x
    exact propext (and_congr Iff.rfl (T.coin_at i p x))
  have hr : B.source.law.prob F = B.keep p i :=
    (B.one_record p (fun a => a.2 i = true)).trans (B.record_coin p i)
  rw [he, B.fresh_independent (T.survived_past i.val p) hf, hr]

end Tests

end

end TotalColoring.Selection

import TotalColoring.SelectionMenuEntries

/-!
# Exact probabilities in a round of the calibrated process

For a fixed path require its trial to succeed and every conflicting
trial to fail. This event uses only the fresh trial bits. Its probability
factors from the vacancy event, which uses only earlier rounds.
The survival probability then reaches the thinning target whenever
the product of the endpoint vacancies loses at most one third.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] {R : ℕ}

namespace BitTable

variable (B : BitTable P R)

/-- An arbitrary prescription of successes and failures on the trial
bits of this round. The thinning bits are left unrestricted. -/
theorem trial_pattern (i : Fin R) (U V : Finset P) (hd : Disjoint U V) :
    B.source.law.prob (fun x =>
      (∀ p ∈ U, (x p).1 i = true) ∧ (∀ p ∈ V, ¬ (x p).1 i = true)) =
      (∏ p ∈ U, B.rate p i) * ∏ p ∈ V, (1 - B.rate p i) := by
  let F (p : P) (a : PathRecord R) : Prop :=
    (p ∈ U → a.1 i = true) ∧ (p ∈ V → ¬ a.1 i = true)
  have he : (fun x : Run P R =>
      (∀ p ∈ U, (x p).1 i = true) ∧ (∀ p ∈ V, ¬ (x p).1 i = true)) =
      (fun x => ∀ p, F p (x p)) := by
    funext x
    exact propext ⟨fun h p => ⟨h.1 p, h.2 p⟩, fun h => ⟨fun p => (h p).1, fun p => (h p).2⟩⟩
  rw [he, records_independent]
  calc
    _ = ∏ p, (if p ∈ U then B.rate p i else 1) *
        (if p ∈ V then 1 - B.rate p i else 1) := by
      apply prod_congr rfl
      intro p _
      by_cases hu : p ∈ U
      · have hv := disjoint_left.mp hd hu
        have hF : F p = (fun a => a.1 i = true) := by funext a; simp [F, hu, hv]
        rw [hF, B.record_trial]
        simp [hu, hv]
      · by_cases hv : p ∈ V
        · have hF : F p = (fun a => pattern ∅ {i} a.1 ∧ pattern ∅ ∅ a.2) := by
            funext a
            simp [pattern, F, hu, hv]
          rw [hF, B.record_pattern p ∅ {i} ∅ ∅ (by simp) (by simp)]
          simp [hu, hv]
        · have hF : F p = (fun _ => True) := by funext a; simp [F, hu, hv]
          rw [hF, Law.prob_true]
          simp [hu, hv]
    _ = _ := by rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter]

end BitTable

/-- This lower bound does not require the other paths to be available.
All their trials can be suppressed independently of the past. -/
theorem Tests.survival_lower (T : Tests P) (B : BitTable P R) (p : P) (i : Fin R)
    (load : ∑ q ∈ (T.tested p).erase p, B.rate q i ≤ 1 / 10) :
    let S := T.schedule R R
    B.source.law.prob (fun x => S.attempt (S.selected i.val) i.val x p) * (9 / 10) ≤
      B.source.law.prob (fun x => T.survived R i.val x p) := by
  let S := T.schedule R R
  let U := (T.tested p).erase p
  let F (x : Run P R) := (x p).1 i = true ∧ ∀ q ∈ U, ¬ (x q).1 i = true
  have hf : Future i.val i.val F := by
    intro x y
    simp [F, splice, front]
  have hF : B.source.law.prob F = B.rate p i * ∏ q ∈ U, (1 - B.rate q i) := by
    simpa [F] using
      B.trial_pattern i {p} U (disjoint_singleton_left.mpr (notMem_erase _ _))
  have hl : 9 / 10 ≤ ∏ q ∈ U, (1 - B.rate q i) := by
    refine le_trans ?_ (failure_product U (fun q => B.rate q i)
      (fun q => (B.hrate q i).1) (fun q => (B.hrate q i).2))
    change (∑ q ∈ U, B.rate q i) ≤ 1 / 10 at load
    linarith only [load]
  have hs : B.source.law.prob (fun x => S.vacant i.val (T.tested p) x ∧ F x) ≤
      B.source.law.prob (fun x => T.survived R i.val x p) := by
    apply Law.prob_mono
    rintro x ⟨ha, hp, hn⟩
    exact ⟨⟨(T.trial_at i p x).mpr hp, ha⟩,
      fun q hq h => hn q hq ((T.trial_at i q x).mp h.1)⟩
  rw [B.fresh_independent (T.vacant_past i.val (T.tested p)) hf, hF, ← mul_assoc] at hs
  dsimp only
  rw [T.attempt_prob B i p]
  exact (mul_le_mul_of_nonneg_left hl
    (mul_nonneg (B.source.law.prob_nonneg _) (B.hrate p i).1)).trans hs

namespace Policy

variable (D : Policy P R) (B : BitTable P R)

/-- The covariance test for two endpoint families, written directly
as an inequality on the probability of simultaneous vacancy. -/
def good (i : Fin R) (U V : Finset P) : Prop :=
  2 / 3 * (D.vacancy B U i * D.vacancy B V i) ≤
    B.source.law.prob (fun x => (D.tests.schedule R R).vacant i.val U x ∧
      (D.tests.schedule R R).vacant i.val V x)

theorem good_symm (i : Fin R) (U V : Finset P) : D.good B i U V ↔ D.good B i V U := by
  unfold good
  rw [mul_comm (D.vacancy B U i) (D.vacancy B V i)]
  simp only [and_comm]

theorem good_empty (i : Fin R) (U : Finset P) : D.good B i U ∅ := by
  have he : (D.tests.schedule R R).vacant i.val ∅ = (fun _ => True) := by
    funext x
    simp [Schedule.vacant]
  unfold good vacancy
  simp only [he, Law.prob_true, and_true, mul_one]
  linarith only [B.source.law.prob_nonneg ((D.tests.schedule R R).vacant i.val U)]

variable {B}

/-- This estimate includes zero-weight paths and zero increments. -/
theorem selection_exact (hB : D.recipe.calibrated B) (p : P) (i : Fin R)
    (load : ∑ q ∈ (D.tests.tested p).erase p, B.rate q i ≤ 1 / 10)
    (hΔ : 0 < D.degree) (ht : 0 ≤ D.target p i)
    (hu : 0 < D.vacancy B (D.left p) i) (hv : 0 < D.vacancy B (D.right p) i)
    (hrate : B.rate p i = trialRate D.degree (D.sigma i) (D.weight p)
      (D.vacancy B (D.left p) i) (D.vacancy B (D.right p) i))
    (ok : D.good B i (D.left p) (D.right p)) :
    B.source.law.prob (fun x => D.tests.accepted R i.val x p) = D.target p i := by
  rw [D.selection_min hB p i ht]
  apply min_eq_right
  have hs := D.tests.survival_lower B p i load
  dsimp only at hs
  rw [D.attempt_eq B p i] at hs
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ok (B.hrate p i).1) (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans hs)
  rw [hrate]
  calc
    _ ≤ 6 / 5 * D.target p i := by linarith only [ht]
    _ = _ := by
      unfold target trialRate
      field_simp
      ring

end Policy

end

end TotalColoring.Selection

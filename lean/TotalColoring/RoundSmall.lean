import TotalColoring.RoundConcentration
import TotalColoring.RoundAvoid
import TotalColoring.SplitError

/-! Section 3. A fixed even moment makes each exceptional probability
small enough for simultaneous avoidance. Its order depends only on the
polynomial bound for the number of readers of one bit. -/

namespace TotalColoring.Round

open Finset

private theorem err_power (d q : ℕ) :
    Split.err d ^ (2 * (2 * (q + 1))) = (d : ℝ) ^ q * ((d : ℝ) ^ (2 * (q + 1)) * d) := by
  have fourth : Split.err d ^ 4 = (d : ℝ) ^ 3 := by
    rw [Split.err, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      show (3 : ℝ) / 4 * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [show 2 * (2 * (q + 1)) = 4 * (q + 1) by omega, pow_mul, fourth, ← pow_mul,
    ← pow_succ, ← pow_add, show 3 * (q + 1) = q + (2 * (q + 1) + 1) by omega]

private theorem risk_bound (q : ℕ) {d : ℕ} {C H u π : ℝ} (hd : 0 < (d : ℝ))
    (nn : 0 ≤ H) (un : 0 ≤ u) (size : u ≤ C * d)
    (large : H * (C ^ 3) ^ (2 * (q + 1)) ≤ d)
    (moment : π * Split.err d ^ (2 * (2 * (q + 1))) ≤ H * (u * C ^ 2) ^ (2 * (q + 1))) :
    π * (d : ℝ) ^ q ≤ 1 := by
  apply le_of_mul_le_mul_right _ (show 0 < (d : ℝ) ^ (2 * (q + 1)) * d by positivity)
  rw [one_mul, mul_assoc, ← err_power]
  refine moment.trans ?_
  calc
    _ ≤ H * (C * d * C ^ 2) ^ (2 * (q + 1)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg un (sq_nonneg _))
        (mul_le_mul_of_nonneg_right size (sq_nonneg _)) _) nn
    _ = (d : ℝ) ^ (2 * (q + 1)) * (H * (C ^ 3) ^ (2 * (q + 1))) := by
      rw [show C * d * C ^ 2 = (d : ℝ) * C ^ 3 by ring, mul_pow, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left large (pow_nonneg hd.le _)

theorem simultaneous (p : ℕ) (C : ℝ) (pos : 1 ≤ C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {I P : Type} [DecidableEq I] [Fintype P] [DecidableEq P]
      (D : Selection.Source P Bool) (all : Finset I) (U : I → Finset P)
      (f : I → (P → Bool) → ℝ),
      (∀ i ∈ all, ((U i).card : ℝ) ≤ C * d) →
      (∀ b, (all.filter fun i => b ∈ U i).card ≤ d ^ p) →
      (∀ i ∈ all, ∀ x y : P → Bool, (∀ j ∈ U i, x j = y j) → f i x = f i y) →
      (∀ i ∈ all, ∀ j ∈ U i, ∀ x y : P → Bool, (∀ k, k ≠ j → x k = y k) →
        |f i x - f i y| ≤ C) →
      ∃ x, ∀ i ∈ all, |f i x - D.law.avg (f i)| ≤ Split.err d := by
  let q := 2 * (p + 2) + 2
  obtain ⟨H, nn, bound⟩ := concentration (2 * (q + 1))
  obtain ⟨n, hn⟩ := exists_nat_ge (max C (H * (C ^ 3) ^ (2 * (q + 1))))
  refine ⟨max 4 n, ?_⟩
  intro d hd I P _ _ _ D all U f size few depends step
  obtain ⟨four, big⟩ := max_le_iff.mp hd
  obtain ⟨cd, large⟩ := max_le_iff.mp (hn.trans (Nat.cast_le.mpr big))
  have dn : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have dp : 0 < Split.err d := Real.rpow_pos_of_pos dn _
  let E (i : I) (x : P → Bool) := i ∈ all ∧ Split.err d < |f i x - D.law.avg (f i)|
  have loc (i : I) : Selection.Depends (U i) (E i) := by
    intro x y h
    by_cases hi : i ∈ all
    · simp [E, hi, depends i hi x y h]
    · simp [E, hi]
  have small (i : I) (hi : i ∈ all) : (U i).card ≤ d ^ (p + 2) := by
    have le : ((U i).card : ℝ) ≤ (d : ℝ) ^ 2 :=
      (size i hi).trans ((mul_le_mul_of_nonneg_right cd dn.le).trans_eq (sq _).symm)
    exact (show (U i).card ≤ d ^ 2 by exact_mod_cast le).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have readers (b : P) : (all.filter fun i => b ∈ U i).card ≤ d ^ (p + 2) :=
    (few b).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have risk (i : I) (hi : i ∈ all) : D.law.prob (E i) * (d : ℝ) ^ q ≤ 1 := by
    apply risk_bound q dn nn (Nat.cast_nonneg _) (size i hi) large
    have event : E i = fun x => Split.err d < |f i x - D.law.avg (f i)| := by
      funext x
      simp [E, hi]
    rw [event]
    exact bound D (U i) (f i) C (Split.err d) (zero_le_one.trans pos) dp
      (depends i hi) (step i hi)
  obtain ⟨x, ok⟩ := avoid (p + 2) four D all U E loc small readers risk
  exact ⟨x, fun i hi => le_of_not_gt fun h => ok i hi ⟨hi, h⟩⟩

end TotalColoring.Round

import MultiMain.MissBounds
import MultiTotalNext.RoundStageAllowance
import TotalColoring.EvenHostPowers

/-!
## A common error bound for the sides and neighborhoods

Apply the degree reserve at the smaller parameter γ/N. This bounds the
accumulated error in the incoming charge by one unit per N vertices.
The sample has a separate bound at degree exponent 7/8.
-/

namespace MultiTotal.Stage

open TotalColoring.Split
noncomputable section

variable {d n N r : ℕ} {γ : ℝ}

structure SideScale (d N : ℕ) (γ : ℝ) : Prop where
  pos : 0 < d
  rate : ∀ {n : ℕ}, n ≤ 2 * ticks d + 1 → 102 * (n : ℝ) * err d ≤ γ / N * d
  error : ∀ {n : ℕ}, n ≤ 2 * ticks d + 1 → (n : ℝ) * (18 * err d) ≤ (d : ℝ) / N
  sample : 2003 * (N : ℝ) * TotalColoring.EvenHost.scale d ≤ d

private theorem sample_bound (dp : 0 < d) (big : (2003 * N)^8 ≤ d) :
    2003 * (N : ℝ) * TotalColoring.EvenHost.scale d ≤ d := by
  have pos : 0 < (d : ℝ) := Nat.cast_pos.mpr dp
  have le : (2003 * (N : ℝ)) ^ (8 : ℕ) ≤ d := by exact_mod_cast big
  have root := Real.rpow_le_rpow (by positivity) le (show (0 : ℝ) ≤ 1 / 8 by norm_num)
  rw [← Real.rpow_natCast_mul (by positivity)] at root
  norm_num at root
  unfold TotalColoring.EvenHost.scale
  refine (mul_le_mul_of_nonneg_right root (by positivity)).trans_eq ?_
  rw [← Real.rpow_add pos, show (1 : ℝ) / 8 + 7 / 8 = 1 by norm_num, Real.rpow_one]

theorem side_scale (N : ℕ) (γ : ℝ) (np : 2 ≤ N) (gp : 0 < γ) (gu : γ ≤ 1) :
    ∃ D : ℕ, ∀ d ≥ D, SideScale d N γ := by
  have Np : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have pos : 0 < γ / N := by positivity
  obtain ⟨D, large⟩ := room 1 (γ / N) zero_lt_one pos
  refine ⟨max D (max 1 ((2003*N)^8)), ?_⟩
  intro d hd
  obtain ⟨le, big⟩ := max_le_iff.mp hd
  obtain ⟨dp, wide⟩ := max_le_iff.mp big
  have h := large d le
  have bound {m : ℕ} (hm : m ≤ 2 * ticks d + 1) :
      102 * (m : ℝ) * err d ≤ γ / N * d := by
    have cap := h.changes
    unfold changes at cap
    have extra : 0 ≤ 200 * Real.log d ^ 2 / (1 * (γ / N)) := by positivity
    have en : 0 ≤ err d := by unfold err; positivity
    have part := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) en
    linarith only [cap, extra, part, h.spare, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) en]
  refine ⟨dp, bound, ?_, sample_bound dp wide⟩
  intro m hm
  have first : γ / N * d ≤ (d : ℝ) / N := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) gu) Np.le
  have en : 0 ≤ (m : ℝ) * err d := by unfold err; positivity
  linarith only [bound hm, first, en]

theorem SideScale.cost (s : SideScale d N γ) (np : 2 ≤ N) (gp : 0 < γ)
    (rd : r ≤ d) (steps : n ≤ 2 * ticks d + 1) :
    (r : ℝ) / ((N*d:ℕ):ℝ) + incomingCost d N r n γ ≤ (2 + 12 / γ) / N := by
  have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr s.pos
  have Np : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have main : (r : ℝ) / ((N*d:ℕ):ℝ) ≤ 1 / (N : ℝ) := by
    rw [Nat.cast_mul]
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr rd) (by positivity)).trans_eq ?_
    field_simp
  have base : 12 * (r : ℝ) / (N * γ * d) ≤ (12 / γ) / N := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rd) (by norm_num)) (by positivity)).trans_eq ?_
    field_simp
  have rest : 102 * (n : ℝ) * err d / (γ * d) ≤ 1 / (N : ℝ) := by
    refine (div_le_div_of_nonneg_right (s.rate steps) (by positivity)).trans_eq ?_
    field_simp
  exact (add_le_add main (add_le_add base rest)).trans_eq (by ring)

end
end MultiTotal.Stage

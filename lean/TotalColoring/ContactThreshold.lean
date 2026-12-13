import TotalColoring.ContactMoments
import TotalColoring.SelectionLocalOutcome

/-! A uniform moment threshold for the two contact tests.
The bound on the product of the maximum weight and the squared mask
budget supplies one factor of the cutoff per pair of moments. -/

namespace TotalColoring.Selection.VacancyData

noncomputable section

def contactCoefficient (R k : ℕ) (Λ K : ℝ) : ℝ :=
  let m : ℝ := ((k * (4 * R + 3) : ℕ) : ℝ)
  Source.budget (fun _ => 1) k *
    (2 * K * (1 + m ^ 2) * ((K + m) * (12 * Λ + m) ^ (4 * R))) ^ k

def contactThreshold (R p : ℕ) (gap Λ c K : ℝ) : ℕ :=
  let k := 16 * (p + 1)
  ⌈contactCoefficient R k Λ K * (4 * c) / gap ^ (2 * k)⌉₊

private theorem unit_budget_nn (k : ℕ) : 0 ≤ Source.budget (fun _ => 1) k := by
  induction k with
  | zero => rw [Source.budget]; exact zero_le_one
  | succ k ih =>
    rw [Source.budget]
    positivity

private theorem single_factor {a b d t K m r : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r)
    (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (upper : b ≤ K)
    (small : a ≤ K * t) (mask : a * d ^ 2 ≤ K * t) :
    a * ((b + m) * ((d + m) ^ 2 * r)) ≤ 2 * K * (1 + m ^ 2) * ((K + m) * r) * t := by
  have hK := hb.trans upper
  have sq : (d + m) ^ 2 ≤ 2 * d ^ 2 + 2 * m ^ 2 := by
    linarith only [sq_nonneg (d - m)]
  have first : a * (d + m) ^ 2 ≤ 2 * K * (1 + m ^ 2) * t := by
    linarith only [mul_le_mul_of_nonneg_left sq ha, mask,
      mul_le_mul_of_nonneg_right small (sq_nonneg m)]
  calc
    _ = a * (d + m) ^ 2 * ((b + m) * r) := by ring
    _ ≤ 2 * K * (1 + m ^ 2) * t * ((K + m) * r) :=
      mul_le_mul first (mul_le_mul_of_nonneg_right (add_le_add_left upper m) hr)
        (by positivity) (by positivity)
    _ = _ := by ring

private theorem scale_risk {p dep : ℕ} {D A t c g : ℝ} (hD : 0 < D) (hA : 0 ≤ A)
    (hg : 0 < g) (scale : D * t ^ 16 = 1) (large : A * (4 * c) / g ≤ D)
    (degree : (dep : ℝ) + 1 ≤ c * D ^ p) :
    A * t ^ (16 * (p + 1)) ≤ localRisk dep * g := by
  have cutoff : t ^ 16 = 1 / D := (eq_div_iff hD.ne').mpr ((mul_comm _ _).trans scale)
  rw [pow_mul, cutoff, div_pow, one_pow, ← mul_div_assoc, mul_one, localRisk,
    div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
  calc
    _ ≤ A * (4 * (c * D ^ p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left degree (by norm_num)) hA
    _ = A * (4 * c) * D ^ p := by ring
    _ ≤ D * g * D ^ p := mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).mp large) (by positivity)
    _ = _ := by ring

section

variable {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [DecidableEq C]
    [Fintype C] {R : ℕ} (W : VacancyData P Z C R)

theorem contactPrice_scale {t a b d K : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (upper : b ≤ K) (small : a ≤ K * t) (mask : a * d ^ 2 ≤ K * t) (k : ℕ) :
    W.contactPrice a b d k ≤ contactCoefficient R k W.budgetConstant K * t ^ k := by
  have hΛ := W.budget_nn
  unfold contactPrice contactCoefficient
  dsimp only
  rw [mul_assoc (Source.budget _ _), ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (unit_budget_nn k)
  exact pow_le_pow_left₀ (by positivity)
    (single_factor (by positivity) (by positivity) ht ha hb upper small mask) k

theorem contactPrice_le_risk {p dep : ℕ} {gap c K t a b d : ℝ}
    (large : (contactThreshold R p gap W.budgetConstant c K : ℝ) ≤ W.degree)
    (degree : (dep : ℝ) + 1 ≤ c * W.degree ^ p) (hgap : 0 < gap)
    (scale : W.degree * t ^ 16 = 1) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (upper : b ≤ K) (small : a ≤ K * t) (mask : a * d ^ 2 ≤ K * t) :
    W.contactPrice a b d (16 * (p + 1)) ≤ localRisk dep * gap ^ (2 * (16 * (p + 1))) := by
  have hΛ := W.budget_nn
  have hK := hb.trans upper
  have coeff : 0 ≤ contactCoefficient R (16 * (p + 1)) W.budgetConstant K := by
    have := unit_budget_nn (16 * (p + 1))
    unfold contactCoefficient
    dsimp only
    positivity
  exact (W.contactPrice_scale ht ha hb upper small mask _).trans
    (scale_risk W.positive coeff (by positivity) scale ((Nat.le_ceil _).trans large) degree)

end

/-- Choose the degree threshold before the finite types, the schedule,
the cutoff and the costs of individual tests. -/
theorem exists_contact_threshold (R p : ℕ) (gap Λ c K : ℝ) (hgap : 0 < gap) :
    ∃ D : ℕ, ∀ {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [DecidableEq C]
      [Fintype C] (W : VacancyData P Z C R) (dep : ℕ) (t a b d : ℝ),
      (D : ℝ) ≤ W.degree → W.budgetConstant = Λ → (dep : ℝ) + 1 ≤ c * W.degree ^ p →
      W.degree * t ^ 16 = 1 → 0 < t → 0 ≤ a → 0 ≤ b → b ≤ K → a ≤ K * t →
      a * d ^ 2 ≤ K * t → W.contactPrice a b d (16 * (p + 1)) ≤
        localRisk dep * gap ^ (2 * (16 * (p + 1))) := by
  refine ⟨contactThreshold R p gap Λ c K, ?_⟩
  intro P Z C _ _ _ _ _ W dep t a b d large hΛ degree scale ht ha hb upper small mask
  exact W.contactPrice_le_risk (by rwa [hΛ]) degree hgap scale ht ha hb upper small mask

end
end TotalColoring.Selection.VacancyData

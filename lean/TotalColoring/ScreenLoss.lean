import TotalColoring.Zones

/-! The two interaction losses for a test set of paths. These bounds
are uniform in the number of vertices of the host. -/

namespace TotalColoring.Oriented.System.Zones

open Finset Selection
noncomputable section

variable {V C A : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype A] {S : Finset V} {n : ℕ} {T τ b ρ : ℝ} {D : System C S n T τ}
    (Z : D.Zones b) (μ : Source (Trial V C n) A) (L : Schedule (Trial V C n) A) (r : ℕ)
    (nn : 0 ≤ ρ) (rate : ∀ q, μ.openRate L q ≤ ρ * full S D.weights q)

include nn rate

omit [Fintype C] [DecidableEq C] in
theorem charge_set (U : Finset (Trial V C n)) {z : ℝ}
    (cap : ∑ q ∈ U, full S D.weights q ≤ z) :
    ∑ q ∈ U, μ.openRate L q ≤ ρ * z := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cap nn)
  rw [mul_sum]
  exact sum_le_sum fun q _ => rate q

theorem single_loss (q : Trial V C n) :
    μ.law.prob (fun x => L.selected r x q) - μ.law.prob (fun x => Z.survives L r x q) ≤
      μ.openRate L q * (ρ * (D.interaction + b)) := by
  have pos : 0 < Z.cap q := Z.positive _
  refine (μ.screening_loss L r encounters Z.sameEnd Z.cap q pos).trans
    (mul_le_mul_of_nonneg_left ?_ (μ.open_nonneg L q))
  rw [mul_add]
  refine add_le_add (charge_set μ L nn rate _ (D.encounter_bound q)) ?_
  rw [div_le_iff₀ (by exact_mod_cast pos : (0 : ℝ) < Z.cap q), mul_assoc]
  exact charge_set μ L nn rate _ (Z.zone_weight q)

theorem loss (U : Finset (Trial V C n)) {z : ℝ} (nonneg : 0 ≤ D.interaction + b)
    (cap : ∑ q ∈ U, full S D.weights q ≤ z) :
    (∑ q ∈ U, μ.law.prob (fun x => L.selected r x q)) -
    (∑ q ∈ U, μ.law.prob (fun x => Z.survives L r x q)) ≤
      ρ * z * (ρ * (D.interaction + b)) := by
  rw [← sum_sub_distrib]
  refine le_trans (sum_le_sum (fun q _ => Z.single_loss μ L r nn rate q)) ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (charge_set μ L nn rate U cap) (mul_nonneg nn nonneg)

end
end TotalColoring.Oriented.System.Zones

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! A two-point quadrature rule for the moment estimate. Center the two
observables. Unless a single point works, a line through the origin must
pass below the graph at one point of each sign. Otherwise the supremum of
the slopes on the positive side gives a linear majorant with integral zero,
so the graph lies on that line almost everywhere. -/

namespace MultiTotal.Moments

open MeasureTheory
noncomputable section

variable {A : Type} [MeasurableSpace A] {μ : Measure A}

private theorem both_signs {x : A → ℝ} (hx : Integrable x μ) (mx : ∫ a, x a ∂μ = 0)
    (nz : ¬ x =ᵐ[μ] 0) (s : Set A) (hs : ∀ᵐ a ∂μ, a ∈ s) :
    (∃ a ∈ s, x a < 0) ∧ (∃ b ∈ s, 0 < x b) := by
  constructor
  · by_contra miss
    apply nz
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hx).mp mx
    exact hs.mono fun a ha => le_of_not_gt fun h => miss ⟨a, ha, h⟩
  · by_contra miss
    apply nz
    have le : x ≤ᵐ[μ] 0 := hs.mono fun b hb => le_of_not_gt fun h => miss ⟨b, hb, h⟩
    exact (integral_eq_iff_of_ae_le hx (integrable_zero _ _ μ) le).mp (by simpa using mx)

private theorem centered_pair [IsProbabilityMeasure μ] {x y : A → ℝ}
    (hx : Integrable x μ) (hy : Integrable y μ) (mx : ∫ a, x a ∂μ = 0)
    (my : ∫ a, y a ∂μ = 0) (s : Set A) (hs : ∀ᵐ a ∂μ, a ∈ s) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t * x a + (1 - t) * x b = 0 ∧ 0 ≤ t * y a + (1 - t) * y b := by
  by_cases point : ∃ a ∈ s, x a = 0 ∧ 0 ≤ y a
  · obtain ⟨a, ha, h, k⟩ := point
    exact ⟨a, ha, a, ha, 0, le_rfl, zero_le_one, by simp [h], by simpa using k⟩
  have nz : ¬ x =ᵐ[μ] 0 := by
    intro eq
    have le : y ≤ᵐ[μ] 0 := by
      filter_upwards [hs, eq] with a ha h
      exact le_of_not_gt fun k => point ⟨a, ha, h, k.le⟩
    have zero := (integral_eq_iff_of_ae_le hy (integrable_zero _ _ μ) le).mp (by simpa using my)
    obtain ⟨a, ha, h, k⟩ := (hs.and (eq.and zero)).exists
    exact point ⟨a, ha, h, k.ge⟩
  have pair : ∃ a ∈ s, ∃ b ∈ s, x a < 0 ∧ 0 < x b ∧
      ∃ c : ℝ, c * x a ≤ y a ∧ c * x b ≤ y b := by
    by_contra miss
    let B : Set ℝ := {r | ∃ b ∈ s, 0 < x b ∧ y b / x b = r}
    have upper (a : A) (ha : a ∈ s) (h : x a < 0) : ∀ r ∈ B, r ≤ y a / x a := by
      rintro _ ⟨b, hb, k, rfl⟩
      exact le_of_not_gt fun gt => miss ⟨a, ha, b, hb, h, k, y b / x b,
        (div_le_iff_of_neg h).mp gt.le, (div_mul_cancel₀ _ k.ne').le⟩
    obtain ⟨⟨a, ha, h⟩, ⟨b, hb, k⟩⟩ := both_signs hx mx nz s hs
    have ne : B.Nonempty := ⟨_, b, hb, k, rfl⟩
    have bd : BddAbove B := ⟨_, upper a ha h⟩
    let c := sSup B
    have major : y ≤ᵐ[μ] fun a => c * x a := by
      filter_upwards [hs] with z hz
      rcases lt_trichotomy (x z) 0 with neg | eq | pos
      · exact (le_div_iff_of_neg neg).mp (csSup_le ne (upper z hz neg))
      · rw [eq, mul_zero]
        exact le_of_not_gt fun hyz => point ⟨z, hz, eq, hyz.le⟩
      · exact (div_le_iff₀ pos).mp (le_csSup bd ⟨z, hz, pos, rfl⟩)
    have tight : y =ᵐ[μ] fun z => c * x z := by
      apply (integral_eq_iff_of_ae_le hy (hx.const_mul c) major).mp
      rw [my, integral_const_mul, mx, mul_zero]
    obtain ⟨⟨i, ⟨hi, ei⟩, ni⟩, ⟨j, ⟨hj, ej⟩, pj⟩⟩ :=
      both_signs hx mx nz {z | z ∈ s ∧ y z = c * x z} (hs.and tight)
    exact miss ⟨i, hi, j, hj, ni, pj, c, ei.ge, ej.ge⟩
  obtain ⟨a, ha, b, hb, h, k, c, lo, hi⟩ := pair
  let t := x b / (x b - x a)
  have den : 0 < x b - x a := sub_pos.mpr (h.trans k)
  have nn : 0 ≤ t := (div_pos k den).le
  have le : t ≤ 1 := (div_le_one den).mpr (by linarith only [h])
  have mix : t * x a + (1 - t) * x b = 0 := by
    unfold t
    linarith only [div_mul_cancel₀ (x b) den.ne']
  refine ⟨a, ha, b, hb, t, nn, le, mix, ?_⟩
  calc
    0 = t * (c * x a) + (1 - t) * (c * x b) := by
      rw [mul_left_comm t, mul_left_comm (1 - t), ← mul_add, mix, mul_zero]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left lo nn)
      (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr le))

/-- Preserve the first mean and dominate the second by a law supported
on at most two points of any prescribed full-measure set. -/
theorem two_point (μ : Measure A) [IsProbabilityMeasure μ] (f g : A → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (s : Set A) (hs : ∀ᵐ x ∂μ, x ∈ s) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t * f a + (1 - t) * f b = (∫ x, f x ∂μ) ∧
      (∫ x, g x ∂μ) ≤ t * g a + (1 - t) * g b := by
  have mean (v : A → ℝ) (hv : Integrable v μ) :
      ∫ x, (v x - ∫ z, v z ∂μ) ∂μ = 0 := by
    rw [integral_sub hv (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  obtain ⟨a, ha, b, hb, t, nn, le, feq, gle⟩ := centered_pair
    (hf.sub (integrable_const (∫ z, f z ∂μ))) (hg.sub (integrable_const (∫ z, g z ∂μ)))
    (mean f hf) (mean g hg) s hs
  simp only [Pi.sub_apply] at feq gle
  refine ⟨a, ha, b, hb, t, nn, le, ?_, ?_⟩
  · linarith only [feq]
  · linarith only [gle]

end
end MultiTotal.Moments

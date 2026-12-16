import MultiMoments.Part
import MultiMoments.Weighted

/-! Apply the two-point rule separately to an opening event and its
complement. The combined law keeps the opening probability and the first
mean while giving an upper bound on the second mean. -/

namespace MultiTotal.Moments

open MeasureTheory
open scoped Classical
noncomputable section

theorem four_point {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (f g : A → ℝ) (fm : Measurable f) (gm : Measurable g)
    (hf : Integrable f μ) (hg : Integrable g μ) (s : Set A) (hs : MeasurableSet s) :
    ∃ ν : Measure A, IsProbabilityMeasure ν ∧ Atomic ν ∧ ν.real s = μ.real s ∧
      (∫ x, f x ∂ν) = (∫ x, f x ∂μ) ∧ (∫ x, g x ∂μ) ≤ (∫ x, g x ∂ν) := by
  obtain ⟨x, r, rn, rt, inS, xf, xg⟩ := part μ f g hf hg s hs
  obtain ⟨y, v, vn, vt, outS, yf, yg⟩ := part μ f g hf hg sᶜ hs.compl
  let a : Four → A := fun b => if b.1 then x b.2 else y b.2
  let p : Four → ℝ := fun b => if b.1 then r b.2 else v b.2
  have pn (b : Four) : 0 ≤ p b := by
    unfold p
    split
    · exact rn _
    · exact vn _
  have parts (u : Four → ℝ) :
      (∑ b, u b) = (∑ j, u (true, j)) + ∑ j, u (false, j) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have pt : ∑ b, p b = 1 := by
    rw [parts]
    change (∑ j, r j) + (∑ j, v j) = 1
    rw [rt, vt, measureReal_add_measureReal_compl hs, probReal_univ]
  refine ⟨weighted a p, weighted_prob a p pn pt, ⟨a, p, pn, pt, rfl⟩, ?_, ?_, ?_⟩
  · have hit (j) : (if x j ∈ s then r j else 0) = r j := by
      rcases inS j with h | h
      · exact ite_eq_left h
      · simp [h]
    have miss (j) : (if y j ∈ s then v j else 0) = 0 := by
      rcases outS j with h | h
      · exact ite_eq_right h
      · simp [h]
    rw [weighted_real a p pn s hs, parts]
    change (∑ j, if x j ∈ s then r j else 0) + (∑ j, if y j ∈ s then v j else 0) = _
    simp only [hit, miss, Finset.sum_const_zero, add_zero, rt]
  · rw [weighted_integral a p pn f fm, parts]
    change (∑ j, r j * f (x j)) + (∑ j, v j * f (y j)) = _
    rw [xf, yf, integral_add_compl hs hf]
  · rw [weighted_integral a p pn g gm, parts, ← integral_add_compl hs hg]
    exact add_le_add xg yg

end
end MultiTotal.Moments

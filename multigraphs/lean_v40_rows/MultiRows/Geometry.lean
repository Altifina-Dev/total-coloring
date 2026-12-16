import MultiPhysical.Zones
import MultiStep.Pair

/-! Mapping the original shores into the expanded vertex set keeps
their sizes and the signed difference of their boundary loads. -/

namespace MultiTotal.Rows

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

private theorem comparable {x y : ℝ} (pos : 0 ≤ x) (gap : |x-y| ≤ 0.1*x) :
    0.9*max x y ≤ min x y := by
  obtain ⟨lo,hi⟩ := abs_le.mp gap
  rcases le_total x y with h | h
  · rw [max_eq_right h,min_eq_left h]
    linarith only [pos,lo]
  · rw [max_eq_left h,min_eq_right h]
    linarith only [hi]

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    (C : Grouping P J) (G : Graph V E) {N d μ : ℕ} {η : ℝ}

theorem geometry (small : η ≤ 0.8*(1/(10*(μ:ℝ))))
    (shape : ∀ i, i ∉ C.K ∨ P.opposite i ≠ i →
      8*(1/(10*(μ:ℝ)))*d ≤ ((P.part i).card:ℝ) ∧
      |((P.part i).card:ℝ) - (P.part (P.opposite i)).card| ≤ η*d) :
    (∀ i, 8*(1/(10*(μ:ℝ)))*d ≤ Walk.width (A C G N d i) (Physical.B C G N d i)) ∧
    (∀ i, (Physical.B C G N d i).Nonempty →
      0.9*Walk.width (A C G N d i) (Physical.B C G N d i) ≤
        min ((A C G N d i).card:ℝ) (Physical.B C G N d i).card) := by
  have active (i : Core C) : (mixed C).head i ∉ C.K ∨
      P.opposite ((mixed C).head i) ≠ (mixed C).head i := by
    by_cases h : (mixed C).head i ∈ C.K
    · exact .inr fun eq => (mixed C).free i (mem_filter.mpr ⟨h,eq⟩)
    exact .inl h
  constructor
  · intro i
    rw [Walk.width,A,card_map,lhs_eq,Grouping.L]
    exact (shape _ (active i)).1.trans (le_max_left _ _)
  intro i hr
  have ne : P.opposite ((mixed C).head i) ≠ (mixed C).head i := by
    intro eq
    simp [Physical.B,rhs_eq,Grouping.R,eq] at hr
  rw [Walk.width,A,Physical.B,card_map,card_map,lhs_eq,rhs_eq,Grouping.L,Grouping.R,
    ite_eq_right ne]
  obtain ⟨lo,gap⟩ := shape _ (active i)
  apply comparable (Nat.cast_nonneg _)
  exact gap.trans (by linarith only [lo,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg d)])

theorem signed (reg : ∀ x, G.deg x = d) (i : Core C)
    (hr : (Physical.B C G N d i).Nonempty) :
    Grouping.weight (P := P) G (lhs C i) - Grouping.weight (P := P) G (rhs C i) =
      (d:ℝ)*(((A C G N d i).card:ℝ)-(Physical.B C G N d i).card) := by
  rw [← card_pos,Physical.B,card_map,rhs_eq] at hr
  rw [A,Physical.B,card_map,card_map,lhs_eq,rhs_eq]
  exact (mixed C).signed G reg i (card_pos.mp hr)

end
end MultiTotal.Rows

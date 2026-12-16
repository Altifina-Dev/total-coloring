import MultiFixedColor.TypedScale
import MultiPlacement.Counts

/-! The representative estimate uses the load of this particular
core, adding the two original shore loads before counting labels. -/

namespace MultiTotal.FixedColor

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype E] {G : Graph V E} {P : Parts I V} [DecidableEq V]
    {C : Grouping P J} {μ d N : ℕ} {a q θ γ : ℝ} (B : Packing C G μ d θ)

theorem typed_weight (C : Grouping P J) (dp : 0 < d) (j : J)
    (left : Stage.density G P d (C.head j) ≤ ((N:ℝ)+2)*a)
    (right : Stage.density G P d (P.opposite (C.head j)) ≤ ((N:ℝ)+2)*a) :
    Grouping.weight (P := P) G (C.body j) ≤ 2*((N:ℝ)+2)*a*d^2 := by
  have one (i) (den : Stage.density G P d i ≤ ((N:ℝ)+2)*a) :
      Grouping.weight (P := P) G (P.part i) ≤ ((N:ℝ)+2)*a*d^2 := by
    rw [Stage.density,div_le_iff₀ (by positivity : 0 < (d:ℝ)^2),partLoad,Nat.cast_sum] at den
    exact den
  have sub : C.R j ⊆ P.part (P.opposite (C.head j)) := by
    unfold Grouping.R
    split
    · exact empty_subset _
    exact Subset.rfl
  have upper : Grouping.weight (P := P) G (C.R j) ≤ ((N:ℝ)+2)*a*d^2 := by
    refine le_trans ?_ (one _ right)
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)
  rw [Grouping.weight,Grouping.body,sum_union (C.disjoint j)]
  exact (add_le_add (one _ left) upper).trans_eq (by ring)

theorem typed_shore (K : Type) (sc : TypedScale N μ d θ γ a q)
    (dp : 0 < d) (j : J)
    (left : Stage.density G P d (C.head j) ≤ ((N:ℝ)+2)*a)
    (right : Stage.density G P d (P.opposite (C.head j)) ≤ ((N:ℝ)+2)*a) (w : Bool) :
    ((B.shore K j w).card:ℝ) ≤ q/10*d := by
  have cap := typed_weight C dp j left right
  have num := Division.numberBound_type μ d N _ θ a sc.mp dp sc.tp sc.tl sc.ap sc.al cap sc.large
  refine le_trans ?_ (((B.label j).size.trans num).trans
    (mul_le_mul_of_nonneg_right sc.room (Nat.cast_nonneg _)))
  rw [B.card_shore,Nat.cast_le]
  cases w
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_right _ _

theorem typed_index (K : Type) (sc : TypedScale N μ d θ γ a q)
    (dp : 0 < d) (i : I) (hi : i ∉ C.K)
    (left : Stage.density G P d i ≤ ((N:ℝ)+2)*a)
    (right : Stage.density G P d (P.opposite i) ≤ ((N:ℝ)+2)*a) :
    ∃ j w, part C (.inl (j,w)) = P.part i ∧ ((B.shore K j w).card:ℝ) ≤ q/10*d := by
  obtain ⟨j,hj⟩ := C.cover i hi
  rcases hj with rfl | rfl
  · exact ⟨j,true,rfl,typed_shore B K sc dp j left right true⟩
  rw [P.inv] at right
  by_cases fixed : P.opposite (C.head j) = C.head j
  · exact ⟨j,true,by rw [fixed]; rfl,typed_shore B K sc dp j right left true⟩
  exact ⟨j,false,ite_eq_right fixed,typed_shore B K sc dp j right left false⟩

end
end MultiTotal.FixedColor

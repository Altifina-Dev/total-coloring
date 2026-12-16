import MultiFixedTrade.Range

/-! On bipartite cores of arbitrary width the mean of the
signed discrepancies controls both the pointwise and total bounds. -/

namespace MultiTotal.FixedTrade

open Finset Graph Bits Trade
open scoped Classical
noncomputable section

variable {p r d : ℕ} {m b κ δ γ : ℝ} {a : Bool} {s : Fin r ⊕ Fin p → ℤ}

structure Wide (f : Fin p → ℤ) (d : ℕ) (m b κ δ : ℝ) : Prop where
  point : ∀ i, |(f i:ℝ)| ≤ 3+m/d
  sum : signedMass f ≤ max (p:ℝ) ((κ+4*δ)*m+6*b*d)

theorem wide_of_range {f : Fin p → ℤ} {θ η : ℝ} (sc : Attach.Scale p d θ γ η)
    (mp : 0 < m) (cost : κ+4*δ ≤ γ/10000) (tiny : b ≤ γ/10000)
    (range : ∀ i j, f i ≤ f j + 2)
    (bound : |((∑ i, f i:ℤ):ℝ)| ≤ (κ+4*δ)*m + 6*b*d) : Wide f d m b κ δ := by
  constructor
  · intro i
    have pos : (0:ℝ) < p := Nat.cast_pos.mpr (Fin.pos i)
    have dp : (0:ℝ) < d := by
      linarith only [sc.large,mul_le_mul_of_nonneg_right sc.gl (Nat.cast_nonneg (α := ℝ) d)]
    have near := range_average (fun j => (f j:ℝ))
      (fun j k => by exact_mod_cast range j k) i
    rw [Fintype.card_fin,← Int.cast_sum] at near
    have avg : |((∑ i, f i:ℤ):ℝ)/p| ≤ 1 + m/d := by
      rw [abs_div,abs_of_pos pos,div_le_iff₀ pos]
      refine bound.trans (le_trans ?_ (mul_le_mul_of_nonneg_left sc.pal (by positivity)))
      rw [add_mul 1,one_mul,show m/d * (γ*d) = m*γ by field_simp]
      linarith only [mul_le_mul_of_nonneg_right cost mp.le,
        mul_le_mul_of_nonneg_right tiny dp.le,mul_pos sc.gp mp,mul_pos sc.gp dp]
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp near).1,(abs_le.mp near).2,
      (abs_le.mp avg).1,(abs_le.mp avg).2]
  · have size := range_two f range
    rw [Fintype.card_fin] at size
    refine le_trans ?_ (max_le_max (le_refl (p:ℝ)) bound)
    unfold signedMass
    exact_mod_cast size

theorem Wide.low {θ η : ℝ} (sc : Attach.Scale p d θ γ η)
    (mp : 0 < m) (short : p ≤ d)
    (old : Placement.OffsetBounds (early s) a d m b (10^8) κ δ)
    (late : Wide (finalPart s) d m b κ δ) (low : mass s < θ*p) :
    bounds s d m (10^8) := by
  have dp : (0:ℝ) < d := by
    linarith only [sc.large,mul_le_mul_of_nonneg_right sc.gl (Nat.cast_nonneg (α := ℝ) d)]
  have one : (1:ℝ) ≤ ⌈m / d⌉₊ := by
    exact_mod_cast (show 1 ≤ ⌈m / d⌉₊ from Nat.ceil_pos.mpr (div_pos mp dp))
  refine ⟨le_of_lt (low.trans_le ?_),late.point,?_,?_⟩
  · linarith only [mp,dp,Nat.cast_le (α := ℝ) |>.mpr short,
      mul_le_mul_of_nonneg_right sc.small (Nat.cast_nonneg (α := ℝ) p)]
  · intro c
    linarith only [one,old.individual c]
  · intro i
    linarith only [one,late.point i,Nat.le_ceil (m/(d:ℝ))]

end
end MultiTotal.FixedTrade

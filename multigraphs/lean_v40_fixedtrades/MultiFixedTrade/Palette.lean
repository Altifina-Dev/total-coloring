import MultiResidual.Theorem
import TotalColoring.FlowPaletteSmall
import TotalColoring.KempeLight

/-! The depth needed for the late palette can be fixed before
the early matching construction. Every sufficiently large dyadic
exponent then gives the required splitting scale. -/

namespace MultiTotal.FixedTrade

open Graph TotalColoring.Flow

def Palette (w q ν z : ℝ) (l : ℕ) : Prop :=
  ∀ d p i : ℕ, p = 2^(i+l) → 20*z*d ≤ (p:ℝ) →
    ∃ a n : ℕ, TotalColoring.Kempe.Scale p d a n (w^2) ν q

theorem palette_small {ν : ℝ} (vp : 0 < ν) (vl : ν ≤ 1) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ c : ℝ, 0 < c ∧
      ∀ w : ℝ, 0 < w → w ≤ c → ∀ z : ℝ, Graph.gain w/32 ≤ 20*z →
        Palette w (tailTheta w) ν z l := by
  obtain ⟨a,ha⟩ : ∃ a : ℕ, 4*85^4 ≤ a := ⟨_,le_rfl⟩
  have ap : 0 < a := lt_of_lt_of_le (by decide) ha
  obtain ⟨c,cp,h⟩ := TotalColoring.Flow.palette_small vp ap
  refine ⟨(a+1)^3,show 0 < (a+1)^3 by positivity,c,cp,?_⟩
  intro w wp small z rate d p i power low
  obtain ⟨_,height,tiny⟩ := h w wp small
  refine ⟨a,i,power,ha,vp,vl,by positivity,height,tiny,?_⟩
  have eq : (10:ℝ)^(-13:ℤ)*w^2 = Graph.gain w := by
    rw [Graph.gain,show (10:ℝ)^(-13:ℤ) = 1/10^13 by norm_num]
    ring
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α := ℝ) d),low]

theorem palette_reserve {μ : ℕ} {w c : ℝ} (mp : 4 ≤ μ) (wp : 0 < w) (wc : w ≤ c)
    (wt : w ≤ fixedScale μ) :
    ∃ z : ℝ, 0 < z ∧ z < c ∧ Graph.gain w/32 ≤ 20*z ∧ 40*z ≤ Graph.gain w/4 ∧
      2*z < 3/(32*(μ:ℝ)) ∧ 20*z ≤ 1/2 ∧ 2*(20*z) < fixedScale μ/4 := by
  have bound := (fixedScale_bounds mp).2.1
  have sq : w^2 ≤ w := by
    rw [pow_two]
    exact mul_le_of_le_one_left wp.le (by linarith only [wt,bound])
  have low : 0 < Graph.gain w := by unfold Graph.gain; positivity
  have high : Graph.gain w ≤ w := by unfold Graph.gain; linarith only [wp,sq]
  have ratio : 3/(32*(μ:ℝ)) = 15/16 * fixedScale μ := by
    unfold fixedScale
    ring
  refine ⟨Graph.gain w/320,by positivity,?_,?_,?_,?_,?_,?_⟩
  · linarith only [wc,low,high]
  · linarith only [low]
  · linarith only [low]
  · rw [ratio]
    linarith only [wt,low,high]
  · linarith only [wt,high,bound]
  · linarith only [wt,low,high]

end MultiTotal.FixedTrade

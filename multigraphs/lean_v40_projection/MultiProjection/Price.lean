import MultiProjection.PriceLimit
import MultiProjection.Cost

/-! Final restrictions on the artificial-edge and coverage costs. -/

namespace MultiTotal.Projection

open Filter Division TotalColoring.Split

structure Prices (d N μ t s : ℕ) (δ : ℝ) : Prop where
  slots : s*(22*err d+2) ≤ (d:ℝ)^((4:ℝ)/5)
  side (w : ℝ) : sideCost d t s δ w ≤ t*w/δ + (d:ℝ)^((4:ℝ)/5)
  regular (y : ℕ) : t*((y:ℝ)/((N*d:ℕ):ℝ)) + regularCost d N μ t s y δ + y ≤
    4*(y:ℝ) + (d:ℝ)^((4:ℝ)/5)
  large (y : ℕ) (hy : y ≤ 1001*(N*d)) :
    t*((y:ℝ)/((N*d:ℕ):ℝ)) + regularCost d N μ t s y δ + 2002*(N:ℝ)*(d:ℝ)^((7:ℝ)/8) ≤
      (1100+4100/δ)*d
  small (y : ℕ) (hy : y ≤ d) :
    t*((y:ℝ)/((N*d:ℕ):ℝ)) + regularCost d N μ t s y δ + 2*(d:ℝ)^((7:ℝ)/8) ≤
      (100+100/δ)*d/N
  total : s*(34*err d) ≤ (d:ℝ)^((4:ℝ)/5)

variable {d N μ s t : ℕ} {δ : ℝ}

private theorem PriceScale.base (p : PriceScale d N μ s δ) (np : 0 < N) (dp : 0 < δ)
    (td : t ≤ d) (y : ℕ) :
    t*((y:ℝ)/((N*d:ℕ):ℝ)) + regularCost d N μ t s y δ ≤
      (1+4/δ)*(y:ℝ)/N + (d:ℝ)^((4:ℝ)/5) := by
  have dr := p.degree
  have nr : 0 < (N:ℝ) := Nat.cast_pos.mpr np
  have main : 3*((t:ℝ)/N + s*((μ:ℝ)+1)*(17*err d))/(δ*d) ≤ (4/δ)/(N:ℝ) := by
    have h : 3*((t:ℝ)/N + s*((μ:ℝ)+1)*(17*err d))*(N:ℝ) ≤ 4*d := by
      rw [mul_assoc,add_mul,div_mul_cancel₀ _ nr.ne']
      linarith only [p.coeff,(Nat.cast_le (α := ℝ)).mpr td]
    rw [div_div,mul_comm δ (N:ℝ),div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← mul_assoc _ (N:ℝ) δ,mul_comm δ (d:ℝ),← mul_assoc (4:ℝ)]
    exact mul_le_mul_of_nonneg_right h dp.le
  have initial : (t:ℝ)*((y:ℝ)/((N*d:ℕ):ℝ)) ≤ y/(N:ℝ) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr td) (by positivity)).trans_eq ?_
    rw [← div_div,mul_comm,div_mul_cancel₀ _ dr.ne']
  have en := zero_le_one.trans p.one
  have cost : (s:ℝ)*(18*err d) ≤ (d:ℝ)^((4:ℝ)/5) := by
    rw [← mul_assoc,mul_comm (s:ℝ)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (18:ℝ) ≤ 34+350/δ by
        exact (by norm_num : (18:ℝ) ≤ 34).trans (le_add_of_nonneg_right (by positivity)))
        (Nat.cast_nonneg s)) en).trans p.sum
  unfold regularCost
  exact (add_le_add initial (add_le_add cost
    (mul_le_mul_of_nonneg_right main (Nat.cast_nonneg y)))).trans_eq (by ring)

set_option maxHeartbeats 600000 in
theorem PriceScale.result (p : PriceScale d N μ s δ) (dp : 0 < δ) (area : 8 ≤ (N:ℝ)*δ)
    (np : 0 < N) (td : t ≤ d) : Prices d N μ t s δ := by
  have one : (1:ℝ) ≤ N := Nat.one_le_cast.mpr np
  have en := zero_le_one.trans p.one
  have total : (s:ℝ)*(34*err d) ≤ (d:ℝ)^((4:ℝ)/5) := by
    rw [← mul_assoc,mul_comm (s:ℝ)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (show 0 ≤ 350/δ by positivity)) (Nat.cast_nonneg s)) en).trans p.sum
  refine ⟨?_,?_,?_,?_,?_,total⟩
  · exact (mul_le_mul_of_nonneg_left (show 22*err d+2 ≤ 34*err d by linarith only [p.one])
      (Nat.cast_nonneg s)).trans total
  · intro w
    unfold sideCost
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl p.sum)
    ring
  · intro y
    have h : 4/δ ≤ (N:ℝ) := (div_le_iff₀ dp).mpr (by linarith only [area])
    have rate : (1+4/δ)/(N:ℝ) ≤ 3 := (div_le_iff₀ (by positivity)).mpr (by linarith only [h,one])
    have ybound := mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α := ℝ) y)
    rw [div_mul_eq_mul_div] at ybound
    linarith only [p.base np dp td y,ybound]
  · intro y hy
    have yn : (y:ℝ) ≤ 1001*((N:ℝ)*d) := by exact_mod_cast hy
    have term : (1+4/δ)*(y:ℝ)/N ≤ (1+4/δ)*(1001*d) := by
      rw [div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left yn (show 0 ≤ 1+4/δ by positivity)).trans_eq (by ring)
    have spare : (d:ℝ)^((4:ℝ)/5) + 2002*(N:ℝ)*(d:ℝ)^((7:ℝ)/8) ≤ d := by
      have cmp := le_mul_of_one_le_left (show 0 ≤ (d:ℝ)^((7:ℝ)/8) by positivity) one
      linarith only [p.root,p.remain,cmp]
    refine (add_le_add (p.base np dp td y) le_rfl).trans ?_
    rw [add_assoc]
    refine (add_le_add term spare).trans ?_
    rw [show (1100+4100/δ)*(d:ℝ) = (1+4/δ)*(1001*d)+d + (98+96/δ)*d by ring]
    exact le_add_of_nonneg_right (by positivity)
  · intro y hy
    have term := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((Nat.cast_le (α := ℝ)).mpr hy) (show 0 ≤ 1+4/δ by positivity)) (Nat.cast_nonneg (α := ℝ) N)
    have spare : (d:ℝ)^((4:ℝ)/5)+2*(d:ℝ)^((7:ℝ)/8) ≤ (d:ℝ)/N := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [p.remain,mul_le_mul_of_nonneg_right p.root (Nat.cast_nonneg (α := ℝ) N),
        show 0 ≤ (N:ℝ)*(d:ℝ)^((7:ℝ)/8) by positivity]
    refine (add_le_add (p.base np dp td y) le_rfl).trans ?_
    rw [add_assoc]
    refine (add_le_add term spare).trans ?_
    rw [show (100+100/δ)*(d:ℝ)/N = (1+4/δ)*d/N + (d:ℝ)/N + (98+96/δ)*d/N by ring]
    exact le_add_of_nonneg_right (by positivity)

theorem prices (N μ : ℕ) {δ : ℝ} (dp : 0 < δ) (area : 8 ≤ (N:ℝ)*δ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ t s : ℕ, t ≤ d → s ≤ 2*stageCount d+1 → Prices d N μ t s δ := by
  have np : 0 < N := by
    by_contra! h
    have hz : N = 0 := by omega
    subst N
    norm_num at area
  obtain ⟨D,p⟩ := eventually_atTop.mp (price_scale N μ np dp)
  exact ⟨D,fun d hd t s td hs => (p d hd s hs).result dp area np td⟩

end MultiTotal.Projection

import MultiTransfer.RateCost
import TotalColoring.FlowWatchGrowth

/-! A common visit threshold for all numbers of colors at most d
and all reserve normalizations at least γ d / 5. -/

namespace MultiTotal.Walk

open Stage
noncomputable section

structure VisitScale (γ ε N : ℝ) (n d r q : ℕ) (u : ℝ) : Prop where
  threshold : 0 < q
  scale : (((2*n+1)*q : ℕ) : ℝ) ≤ (d:ℝ)^((7:ℝ)/8)
  sets : let b := 2 * 10^8 * (d:ℝ)^((1:ℝ)/3)
         12 * (2*b + 4002*N*d*visitCost n (10^8) ε u b (100/(γ*d))) ≤ q
  points : let b := 2 * 10^8 * (d:ℝ)^((1:ℝ)/3)
           12 * (allowance d + r*visitCost n (10^8) ε u b (100/(γ*d))) ≤ q
  watch : ((2*n+1 : ℝ) * (↑(d+2 : ℕ) + 1)) * (1/2 : ℝ)^q ≤ 1/128
  pairs : let b := 2 * 10^8 * (d:ℝ)^((1:ℝ)/3)
          2*(n:ℝ)*visitCost n (10^8) ε u b (100/(γ*d)) +
            n*insertionCost n r (allowance d) ε u b (100/(γ*d)) ≤ 1/100

set_option maxHeartbeats 800000 in
theorem visit_budget {γ ε N : ℝ} (gp : 0 < γ) (ep : 0 < ε) (np : 1 ≤ N) (n : ℕ) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ q : ℕ, ∀ r ≤ d, ∀ u : ℝ, γ*d/5 ≤ u → VisitScale γ ε N n d r q u := by
  let v := visitCoefficient γ ε n
  let i := insertCoefficient γ ε n
  let A := max (512 * (2*n+1 : ℝ))
    (max (12 * (4*10^8 + 4002 * N * v)) (12 * (1 + v)))
  let B := max ((2*n+1 : ℝ) * (A+1)) (100 * (2*n*v+n*i))
  obtain ⟨D, large⟩ := TotalColoring.Host.Parts.visit_growth B
  refine ⟨D, ?_⟩
  intro d hd
  obtain ⟨one, paid⟩ := large d hd
  have major : 1 ≤ allowance d := (TotalColoring.Host.Parts.allowance_minor one).1
  have minor : (d:ℝ)^((1:ℝ)/3) ≤ allowance d :=
    (TotalColoring.Host.Parts.allowance_minor one).2
  have dp := zero_lt_one.trans_le one
  have ap : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have dn := zero_le_one.trans major
  have cp := mul_pos ap (zero_lt_one.trans_le major)
  let q := ⌈A * allowance d⌉₊
  have low : A * allowance d ≤ q := Nat.le_ceil _
  have low' := fun {x : ℝ} (h : x ≤ A) => (mul_le_mul_of_nonneg_right h dn).trans low
  have high : (q : ℝ) ≤ (A+1) * allowance d := by
    refine le_trans (Nat.ceil_lt_add_one cp.le).le ?_
    rw [add_mul, one_mul]
    exact add_le_add le_rfl major
  have enough := fun {x : ℝ} (h : x ≤ B) => (mul_le_mul_of_nonneg_right h dn).trans paid
  refine ⟨q, ?_⟩
  intro r rd u hu
  let b := 2 * 10^8 * (d:ℝ)^((1:ℝ)/3)
  let V := visitCost n (10^8) ε u b (100/(γ*d))
  let J := insertionCost n r (allowance d) ε u b (100/(γ*d))
  have up : 0 < u := lt_of_lt_of_le (by positivity) hu
  have vn : 0 ≤ V := by unfold V visitCost b; positivity
  have nn := zero_le_one.trans np
  have costs : (d:ℝ) * V ≤ v * allowance d ∧ (d:ℝ) * J ≤ i * allowance d :=
    rate_costs gp ep one rd hu n
  refine ⟨Nat.cast_pos.mp (cp.trans_le low), ?_, ?_, ?_,
    TotalColoring.Host.Parts.visit_incidence_scale one (low' (le_max_left _ _)), ?_⟩
  · push_cast
    exact (mul_le_mul_of_nonneg_left high (by positivity : 0 ≤ (2*n+1 : ℝ))).trans
      ((mul_assoc _ _ _).symm.trans_le (enough (le_max_left _ _)))
  · change 12 * (2*b + 4002*N*d*V) ≤ q
    refine le_trans ?_ (low' (le_trans (le_max_left _ _) (le_max_right _ _)))
    rw [mul_assoc (4002*N) (d:ℝ), mul_assoc 12, add_mul, mul_assoc (4002*N)]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_
      (mul_le_mul_of_nonneg_left costs.1 (by positivity))) (by norm_num)
    unfold b
    linarith only [minor]
  · change 12 * (allowance d + r*V) ≤ q
    refine le_trans ?_ (low' (le_trans (le_max_right _ _) (le_max_right _ _)))
    rw [mul_assoc 12, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rd) vn).trans costs.1)) (by norm_num)
  · change 2*(n:ℝ)*V + n*J ≤ 1/100
    have fit : 100 * (2*n*v+n*i) * allowance d ≤ d :=
      (enough (le_max_right _ _)).trans
        ((Real.rpow_le_rpow_of_exponent_le one (show (7:ℝ)/8 ≤ 1 by norm_num)).trans_eq
          (Real.rpow_one _))
    apply le_of_mul_le_mul_left _ dp
    linarith only [fit, mul_le_mul_of_nonneg_left costs.1 (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left costs.2 (Nat.cast_nonneg (α := ℝ) n)]

end
end MultiTotal.Walk

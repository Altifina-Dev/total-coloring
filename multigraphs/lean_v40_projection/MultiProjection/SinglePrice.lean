import MultiProjection.Price

/-! The singleton allowance includes one extra unit for restriction. -/

namespace MultiTotal.Projection

open Filter Division TotalColoring.Split

theorem single_price (N μ : ℕ) {δ : ℝ} (dp : 0 < δ) (area : 8 ≤ (N:ℝ)*δ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ t s : ℕ, t ≤ d → s ≤ 2*stageCount d+1 →
      t*((1:ℝ)/((N*d:ℕ):ℝ)) + regularCost d N μ t s 1 δ + 1 ≤ (d:ℝ)^((4:ℝ)/5) := by
  have np : 0 < N := by
    by_contra! h
    have hz : N = 0 := by omega
    subst N
    norm_num at area
  obtain ⟨D,p⟩ := eventually_atTop.mp (price_scale N μ np dp)
  refine ⟨D,?_⟩
  intro d hd t s td hs
  let m := 2*stageCount d+1
  have top := p d hd m le_rfl
  have full := (top.result dp area np td).total
  have two := ((p d hd s hs).result dp area np td).regular 2
  have spread : 8 + (s:ℝ)*(18*err d) ≤ (d:ℝ)^((4:ℝ)/5) := by
    have first : (1:ℝ) ≤ m := Nat.one_le_cast.mpr (by unfold m; omega)
    have one : (1:ℝ) ≤ m*err d := one_le_mul_of_one_le_of_one_le first top.one
    have less := mul_le_mul_of_nonneg_right (show (s:ℝ) ≤ m from Nat.cast_le.mpr hs)
      (zero_le_one.trans top.one)
    linarith only [one,less,full]
  have twice : 2*(t*((1:ℝ)/((N*d:ℕ):ℝ)) + regularCost d N μ t s 1 δ + 1) =
      (t*((2:ℝ)/((N*d:ℕ):ℝ)) + regularCost d N μ t s 2 δ + 2) + s*(18*err d) := by
    unfold regularCost
    push_cast
    ring
  rw [Nat.cast_ofNat] at two
  linarith only [twice,two,spread]

end MultiTotal.Projection

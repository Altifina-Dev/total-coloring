import TotalColoring.FlowTransferBudget

/-! The two budgets for the signed errors have different roles.
The sum of absolute values is allowed a term proportional to the
core width. On cores of width at most twice the degree the total
signed error is absorbed by the number of late colors. -/

namespace TotalColoring.Host

noncomputable section

def pairCap : ℕ := 20 + 2 * (10 + 6*85^4)

structure SignScale (γ s η κ δ : ℝ) (d p : ℕ) : Prop where
  gp : 0 < γ
  gl : γ ≤ 1
  dp : 0 < d
  tiny : κ + 4*δ ≤ γ/1000
  cut : η ≤ γ/1000
  gap : 32/(γ*s) ≤ γ/100
  error : 2*(d:ℝ)^((9:ℝ)/10) ≤ γ*d/100
  low : γ*d ≤ p
  high : (p:ℝ) ≤ (d:ℝ)/100

variable {γ s η κ δ : ℝ} {d r p : ℕ}

theorem sign_scale (gp : 0 < γ) (gl : γ ≤ 1) (tiny : κ + 4*δ ≤ γ/1000)
    (cut : η ≤ γ/1000) (gap : 32/(γ*s) ≤ γ/100) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ p : ℕ, γ*d ≤ p → (p:ℝ) ≤ (d:ℝ)/100 → SignScale γ s η κ δ d p := by
  obtain ⟨D,hi⟩ := exists_nat_ge ((200 / γ)^10)
  refine ⟨max D 1,?_⟩
  intro d hd p low high
  obtain ⟨a,b⟩ := max_le_iff.mp hd
  refine ⟨gp,gl,b,tiny,cut,gap,?_,low,high⟩
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr b
  have le := Real.rpow_le_rpow (by positivity) (hi.trans (Nat.cast_le.mpr a))
    (by norm_num : (0:ℝ) ≤ 1/10)
  rw [← Real.rpow_natCast_mul (by positivity)] at le
  norm_num at le
  have fee := mul_le_mul_of_nonneg_right ((div_le_iff₀ gp).mp le)
    (Real.rpow_nonneg pos.le (9/10:ℝ))
  rw [mul_right_comm _ γ, ← Real.rpow_add pos, show (1:ℝ)/10 + 9/10 = 1 by norm_num,
    Real.rpow_one] at fee
  linarith only [fee]

variable (h : SignScale γ s η κ δ d p) {m x y : ℝ}
include h

theorem SignScale.total (rd : r ≤ d) (mp : 0 ≤ m)
    (all : x ≤ r + (κ+4*δ)*m)
    (sig : y ≤ (κ+4*δ)*m + 32*d/(γ*s) + 2*(d:ℝ)^((9:ℝ)/10))
    {a : ℝ} (side : a ≤ η*d) :
    x + y + 2*a + 4*p ≤ 11/10*(d:ℝ) + 1/100*m := by
  have dn := Nat.cast_nonneg (α := ℝ) d
  have rate := mul_le_mul_of_nonneg_right h.tiny mp
  have rate' := mul_le_mul_of_nonneg_right h.gl mp
  have gap := mul_le_mul_of_nonneg_right h.gap dn
  rw [div_mul_eq_mul_div] at gap
  linarith only [all,sig,side,rate,rate',mp,gap,h.error,h.high,dn,
    mul_le_mul_of_nonneg_right h.gl dn,mul_le_mul_of_nonneg_right h.cut dn,
    (Nat.cast_le.mpr rd : (r:ℝ) ≤ d)]

theorem SignScale.slack (mp : 0 ≤ m) (small : m ≤ 2*d)
    (sig : y ≤ (κ+4*δ)*m + 32*d/(γ*s) + 2*(d:ℝ)^((9:ℝ)/10))
    {a : ℝ} (side : a ≤ η*d) :
    y + 2*a ≤ p := by
  have dn := Nat.cast_nonneg (α := ℝ) d
  have rate := mul_le_mul_of_nonneg_right h.tiny mp
  have gap := mul_le_mul_of_nonneg_right h.gap dn
  rw [div_mul_eq_mul_div] at gap
  linarith only [sig,side,rate,gap,h.error,h.low,
    mul_le_mul_of_nonneg_left small h.gp.le,mul_le_mul_of_nonneg_right h.cut dn,
    mul_nonneg h.gp.le dn]

theorem SignScale.individual (small : m ≤ 2*d)
    (le : x ≤ 2 + (11 + 6*85^4) * ⌈m / d⌉₊) : x ≤ pairCap := by
  have low : (⌈m / d⌉₊ : ℝ) ≤ 2 := by
    refine le_trans (Nat.cast_le.mpr (show ⌈m / d⌉₊ ≤ 2 from Nat.ceil_le.mpr ?_)) (by norm_num)
    push_cast
    exact (div_le_iff₀ (Nat.cast_pos.mpr h.dp)).mpr small
  unfold pairCap
  push_cast
  linarith only [le,low]

end
end TotalColoring.Host

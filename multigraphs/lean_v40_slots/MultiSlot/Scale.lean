import MultiOwner.Limits

/-! Scale comparisons for the vertex and unused slots. -/

namespace MultiTotal.Slots

open Owners

def charge : ℕ := 40*(10^8+10)

theorem charge_large : 7 ≤ charge := by decide

structure Scale (d p : ℕ) (a z l ρ ν θ η : ℝ) : Prop where
  limits : Limits a charge z l ρ ν
  thin : η ≤ z
  tiny : η ≤ 1/100000
  space : 200*η ≤ ρ/2
  plenty : 1000*(charge:ℝ)*η*d ≤ θ/100000*p/2
  many : 6*(charge:ℝ)+5 ≤ z*d
  large : 80 ≤ l/8*d
  big : 100 ≤ d
  spread : 2*θ ≤ a

namespace Scale

variable {d p : ℕ} {a z l ρ ν θ η : ℝ} (h : Scale d p a z l ρ ν θ η)

include h

theorem wide (nonneg : 0 ≤ η) : 400*η*d ≤ θ/100000*p/2 := by
  apply le_trans _ h.plenty
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (by
    linarith only [show (7:ℝ) ≤ charge by exact_mod_cast charge_large]) nonneg

theorem density : η ≤ 100*z := by
  linarith only [h.thin,h.limits.root]

theorem small : z ≤ 1/10000 := by
  linarith only [h.limits.close,h.limits.width_le,h.limits.spread]

theorem orders {m : ℕ} (size : |(m:ℝ) - d| ≤ 2*ρ*d) :
    0.49*d ≤ (m:ℝ) ∧ (m:ℝ) ≤ 1.01*d := by
  have rho : ρ ≤ 1/1000 := by linarith only [h.limits.close,h.limits.width_le]
  have dn := Nat.cast_nonneg (α := ℝ) d
  obtain ⟨lb,ub⟩ := abs_le.mp size
  constructor <;> linarith only [lb,ub,dn,mul_le_mul_of_nonneg_right rho dn]

theorem ordinary_room {m : ℕ} (lower : 0.49*d ≤ (m:ℝ)) :
    101*z*d+2+3*(a*d+1) ≤ m := by
  have dn := Nat.cast_nonneg (α := ℝ) d
  have high : (100:ℝ) ≤ d := by exact_mod_cast h.big
  linarith only [lower,high,mul_le_mul_of_nonneg_right h.small dn,
    mul_le_mul_of_nonneg_right h.limits.tiny dn]

theorem paired_room : 2*z*d+3*(charge:ℝ)+7*(a*d+1) ≤ 0.18*d := by
  have dn := Nat.cast_nonneg (α := ℝ) d
  have high : (100:ℝ) ≤ d := by exact_mod_cast h.big
  linarith only [h.many,high,mul_le_mul_of_nonneg_right h.small dn,
    mul_le_mul_of_nonneg_right h.limits.tiny dn]

end Scale
end MultiTotal.Slots

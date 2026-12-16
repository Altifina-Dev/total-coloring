import MultiSlot.Scale
import MultiTotalNext.SelectedBounds

/-! Choose the extraction size before the degree. The degree threshold
works for every late palette containing at least γ times the degree
many colors. -/

namespace MultiTotal.Slots

open Graph

theorem scale_eventually (N : ℕ) {a z l ρ ν θ γ : ℝ}
    (lim : Owners.Limits a charge z l ρ ν) (zp : 0 < z)
    (tp : 0 < θ) (ts : 2*θ ≤ a) (gp : 0 < γ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ p : ℕ, γ*d ≤ p →
      Scale d p a z l ρ ν θ (3*Selection.rate N n) := by
  have cp : 0 < 1000*(charge:ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) charge_large))
  let u := min (z/4) ((θ/100000*γ/2)/(1000*(charge:ℝ)))
  have up : 0 < u := lt_min (by positivity) (div_pos (by positivity) cp)
  obtain ⟨A,big⟩ := exists_nat_ge (3*(N:ℝ)/u)
  refine ⟨max A 1,?_⟩
  intro n hn
  obtain ⟨large,one⟩ := max_le_iff.mp hn
  have small : 3*Selection.rate N n ≤ u := by
    unfold Selection.rate
    rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ (Nat.cast_pos.mpr one)]
    exact (div_le_iff₀' up).mp (big.trans (Nat.cast_le.mpr large))
  obtain ⟨thin,price⟩ := le_min_iff.mp small
  obtain ⟨B,many⟩ := exists_nat_ge ((6*(charge:ℝ)+5)/z)
  obtain ⟨C,wide⟩ := exists_nat_ge (80/(l/8))
  refine ⟨max 100 (max B C),?_⟩
  intro d hd p pal
  obtain ⟨high,rest⟩ := max_le_iff.mp hd
  obtain ⟨hb,hc⟩ := max_le_iff.mp rest
  have lp : 0 < l/8 := div_pos lim.width_pos (by norm_num)
  refine ⟨lim,by linarith only [thin,zp],?_,?_,?_,
    (div_le_iff₀' zp).mp (many.trans (Nat.cast_le.mpr hb)),
    (div_le_iff₀' lp).mp (wide.trans (Nat.cast_le.mpr hc)),high,ts⟩
  · linarith only [thin,lim.spread,lim.close,lim.width_le]
  · linarith only [thin,lim.spread]
  · have cost := mul_le_mul_of_nonneg_right ((le_div_iff₀' cp).mp price)
      (Nat.cast_nonneg (α := ℝ) d)
    linarith only [cost,mul_le_mul_of_nonneg_left pal tp.le]

end MultiTotal.Slots

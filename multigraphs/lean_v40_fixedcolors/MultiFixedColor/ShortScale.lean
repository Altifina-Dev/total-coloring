import MultiType.Scale

/-! Margins for selecting independent pairs, excluding heavily
forbidden colors and assigning unused colors. The odd-column bound
is needed only in a grouped part below the palette size. -/

namespace MultiTotal.FixedColor

variable {N d m k : ℕ} {a b q t ρ : ℝ}

theorem short_floor (sc : Typed.Small N a q b ρ) (sz : Typed.Size N d b ρ)
    (low : 7*t*d ≤ (m:ℝ)) (small : m < d+2) (count : k ≤ d+2)
    (tp : 0 < t) (ts : t ≤ 1/40) (rho : ρ ≤ t/100)
    (tiny : 10000*((N:ℝ)+5)*a ≤ ρ*t)
    (extra : (k:ℝ) ≤ 1.5*m ∨ 0.52*d ≤ (m:ℝ)) :
    let p := ⌊ρ*d/5⌋₊
    4*(p:ℝ)*m ≤ 2*ρ*d^2 ∧ 2*((N:ℝ)+2)*a*d/t ≤ p ∧
      k ≤ 2*(m-p) ∧ 4*a*d + t*d ≤ ((m-p:ℕ):ℝ) ∧
      (k:ℝ)/2+t*d/2 ≤ ((m-p:ℕ):ℝ) ∧ ((m-p:ℕ):ℝ) ≤ (1-ρ/10)*d := by
  intro p
  have dn := Nat.cast_nonneg (α := ℝ) d
  have high : (m:ℝ) < d+2 := by exact_mod_cast small
  have cols : (k:ℝ) ≤ d+2 := by exact_mod_cast count
  have rp := sz.rp
  have top : (p:ℝ) ≤ ρ*d/5 := Nat.floor_le (by positivity)
  have bottom : ρ*d/5 < (p:ℝ)+1 := Nat.lt_floor_add_one _
  have small_rho := mul_le_mul_of_nonneg_right rho dn
  have upper_t := mul_le_mul_of_nonneg_right ts dn
  have le : p ≤ m := (Nat.cast_le (α := ℝ)).mp (by
    linarith only [low,top,small_rho,sz.large])
  have lower : (k:ℝ)/2+t*d/2 ≤ ((m-p:ℕ):ℝ) := by
    rw [Nat.cast_sub le]
    rcases extra with light | big
    · linarith only [top,low,light,small_rho,sz.large]
    · linarith only [top,big,cols,small_rho,upper_t,sz.large]
  have upper : ((m-p:ℕ):ℝ) ≤ (1-ρ/10)*d := by
    rw [Nat.cast_sub le]
    linarith only [high,bottom,sz.large]
  have nd := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) sc.positive.le
  refine ⟨?_,?_,?_,?_,lower,upper⟩
  · have dd : (m:ℝ) ≤ 2*d := by
      linarith only [high,sz.large,mul_le_mul_of_nonneg_right sz.rs dn]
    have cost := mul_le_mul top dd (Nat.cast_nonneg m) (by positivity)
    linarith only [cost,mul_nonneg rp.le (sq_nonneg (d:ℝ))]
  · have bound : 2*((N:ℝ)+2)*a/t ≤ ρ/100 := by
      rw [div_le_iff₀ tp]
      linarith only [tiny,nd,sc.positive]
    rw [mul_div_right_comm]
    linarith only [mul_le_mul_of_nonneg_right bound dn,bottom,sz.large]
  · exact_mod_cast (show (k:ℝ) ≤ 2*((m-p:ℕ):ℝ) by
      linarith only [lower,mul_nonneg tp.le dn])
  · rw [Nat.cast_sub le]
    have an : 4*a ≤ ρ := by linarith only [nd,sc.positive,sc.floor]
    linarith only [low,top,small_rho,sz.large,mul_le_mul_of_nonneg_right an dn]

theorem short_unused (sz : Typed.Size N d b ρ)
    (tp : 0 < t) (tiny : 10000*((N:ℝ)+5)*a ≤ ρ*t) (fee : q ≤ t/10)
    (tail : Typed.limit N b ≤ t*d/10) :
    q*d + Typed.uses N b + ((N:ℝ)+5)*(a*d+1) ≤ 7*t*d := by
  have dn := Nat.cast_nonneg (α := ℝ) d
  have cost : ((N:ℝ)+5)*a ≤ t := by
    linarith only [tiny,mul_le_mul_of_nonneg_right sz.rs tp.le,tp]
  linarith only [tail,mul_nonneg tp.le dn,mul_le_mul_of_nonneg_right fee dn,
    mul_le_mul_of_nonneg_right cost dn,(Typed.enough N b sz.bp sz.bs).2.1]

end MultiTotal.FixedColor

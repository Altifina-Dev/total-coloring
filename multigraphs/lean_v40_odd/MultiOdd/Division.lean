import MultiGroup.Layer

/-! Count the pairs of representatives separated by a cut, before
multiplication by the common layer. The smaller side of the cut
can be either the inside or the outside. -/

namespace MultiTotal.Odd

structure Division (k j e : ℕ) : Prop where
  one : j = 1 → 999*k ≤ 1000*e
  many : 2 ≤ j → 199*k ≤ 100*e

variable {k a b i j : ℕ}

private theorem ordinary_side (big : 1000 ≤ k) (total : i+j = k) (small : i ≤ j) :
    Division k i (i*j) := by
  constructor
  · rintro rfl
    rw [one_mul]
    omega
  · intro two
    have low : (1000:ℝ) ≤ k := by exact_mod_cast big
    have sum : (i:ℝ)+j = k := by exact_mod_cast total
    have hi : (2:ℝ) ≤ i := by exact_mod_cast two
    have hj : (2:ℝ) ≤ j := by exact_mod_cast two.trans small
    have prod := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)
    exact_mod_cast (show 199*(k:ℝ) ≤ 100*((i:ℝ)*j) by linarith only [prod,low,sum])

theorem ordinary_division (big : 1000 ≤ k) (hi : i ≤ k) :
    Division k (min i (k-i)) (i*(k-i)) := by
  rcases le_total i (k-i) with h | h
  · rw [min_eq_left h]
    exact ordinary_side big (by omega) h
  · rw [min_eq_right h,mul_comm]
    exact ordinary_side big (by omega) h

private theorem paired_side {x y u v : ℕ} (big : 1000 ≤ k)
    (left : 999*k ≤ 1000*(x+u)) (right : 999*k ≤ 1000*(y+v)) (small : x+y ≤ k) :
    Division k (x+y) (x*v+y*u) := by
  constructor
  · intro one
    rcases (show x = 1 ∧ y = 0 ∨ x = 0 ∧ y = 1 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa only [one_mul,zero_mul,add_zero,zero_add] using right
    · simpa only [one_mul,zero_mul,add_zero,zero_add] using left
  · intro two
    have lo : (1000:ℝ) ≤ k := by exact_mod_cast big
    have l : 999*(k:ℝ) ≤ 1000*((x:ℝ)+u) := by exact_mod_cast left
    have r : 999*(k:ℝ) ≤ 1000*((y:ℝ)+v) := by exact_mod_cast right
    have top : (x:ℝ)+y ≤ k := by exact_mod_cast small
    have low : (2:ℝ) ≤ (x:ℝ)+y := by exact_mod_cast two
    have prod := mul_nonneg (sub_nonneg.mpr low)
      (show 0 ≤ 999*(k:ℝ)-500*((x:ℝ)+y+2) by linarith only [top,lo])
    have cut : 199*(k:ℝ) ≤ 100*((x:ℝ)*v+y*u) := by
      linarith only [lo,prod,sq_nonneg ((x:ℝ)-y),
        mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) y),
        mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α := ℝ) x)]
    exact_mod_cast cut

theorem paired_division (big : 1000 ≤ k)
    (left : 999*k ≤ 1000*a ∧ a ≤ k) (right : 999*k ≤ 1000*b ∧ b ≤ k)
    (hi : i ≤ a) (hj : j ≤ b) :
    Division k (min (i+j) ((a-i)+(b-j))) (i*(b-j)+j*(a-i)) := by
  rcases le_total (i+j) ((a-i)+(b-j)) with h | h
  · rw [min_eq_left h]
    exact paired_side big (by omega) (by omega) (by omega)
  · rw [min_eq_right h,mul_comm i,mul_comm j,add_comm ((b-j)*i)]
    exact paired_side big (by omega) (by omega) (by omega)

end MultiTotal.Odd

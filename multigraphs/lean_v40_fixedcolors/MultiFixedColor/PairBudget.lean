import MultiSlot.PairedCounts

/-! Rounding the designations on a shore leaves at least t times d slots.
The grouped and ungrouped discrepancy bounds give different estimates
for this remainder, with the same conclusion. -/

namespace MultiTotal.FixedColor.Paired

open Finset

variable {d g m n k r l : ℕ} {t η : ℝ} {C : Type}

structure Budget (d g m r l : ℕ) (t : ℝ) (F : Finset C) : Prop where
  designate : l + F.card*(2*g) ≤ r
  fit : l ≤ m
  fill : m-l ≤ 18*(d/16)
  many : t*d ≤ ((m-l:ℕ):ℝ)

theorem menu (ts : t ≤ 1/40) (large : 100 ≤ t*d) (en : 0 ≤ η) (tiny : η ≤ t/10000)
    (size : 7*t*d ≤ (m:ℝ)) (diff : |(m:ℝ)-n| ≤ η*d)
    (shape : (k:ℝ) ≤ 1.5*max (m:ℝ) n ∨
      (0.52*d ≤ max (m:ℝ) n ∧ (k:ℝ) ≤ 0.55*d + 0.01*max (m:ℝ) n))
    (count : r+n = k+m) (round : 2*l ≤ r+1) : (l:ℝ) + t*d ≤ m := by
  have eq : (r:ℝ)+n = k+(m:ℝ) := by exact_mod_cast count
  have rounded : 2*(l:ℝ) ≤ r+1 := by exact_mod_cast round
  have near : max (m:ℝ) n ≤ m + η*d :=
    max_le (le_add_of_nonneg_right (by positivity)) (by linarith only [(abs_le.mp diff).1])
  have dn := Nat.cast_nonneg (α := ℝ) d
  have err := mul_le_mul_of_nonneg_right tiny dn
  rcases shape with grouped | ⟨wide,loose⟩
  · linarith only [eq,rounded,near,(abs_le.mp diff).2,size,grouped,large,err]
  · linarith only [eq,rounded,near,(abs_le.mp diff).2,wide,loose,large,err,
      mul_le_mul_of_nonneg_right ts dn]

theorem budget (F : Finset C) (big : 1000 ≤ d) (gg : 18 ≤ g)
    (tp : 0 < t) (ts : t ≤ 1/40) (large : 100 ≤ t*d) (en : 0 ≤ η) (tiny : η ≤ t/10000)
    (size : 7*t*d ≤ (m:ℝ) ∧ (m:ℝ) ≤ 1.06*d)
    (diff : |(m:ℝ)-n| ≤ η*d)
    (shape : (k:ℝ) ≤ 1.5*max (m:ℝ) n ∨
      (0.52*d ≤ max (m:ℝ) n ∧ (k:ℝ) ≤ 0.55*d + 0.01*max (m:ℝ) n))
    (few : (F.card:ℝ) ≤ η*d) (lower : F.Nonempty → 5*(g:ℝ)*η*d ≤ k)
    (count : r+n = k+m) (round : 2*l ≤ r+1) : Budget d g m r l t F := by
  have slack := menu ts large en tiny size.1 diff shape count round
  have fit : l ≤ m := by
    exact_mod_cast (le_trans (le_add_of_nonneg_right (a := (l:ℝ))
      (show 0 ≤ t*d from mul_nonneg tp.le (Nat.cast_nonneg _))) slack)
  refine ⟨?_,fit,?_,?_⟩
  · by_cases hf : F.Nonempty
    · have eq : (r:ℝ)+n = k+(m:ℝ) := by exact_mod_cast count
      have ge : 1 ≤ (g:ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
      have pay : 2*((F.card:ℝ)*(2*g)) ≤ r := by
        linarith only [eq,(abs_le.mp diff).1,lower hf,
          mul_le_mul_of_nonneg_right few (show 0 ≤ 2*(g:ℝ) by positivity),
          mul_le_mul_of_nonneg_right ge (show 0 ≤ η*d by positivity)]
      have : 2*(F.card*(2*g)) ≤ r := by exact_mod_cast pay
      omega
    · rw [not_nonempty_iff_eq_empty.mp hf,card_empty,zero_mul,add_zero]
      omega
  · have le : 100*m ≤ 106*d := by
      exact_mod_cast (show 100*(m:ℝ) ≤ 106*d by linarith only [size.2])
    omega
  · rw [Nat.cast_sub fit]
    linarith only [slack]

theorem space (F H : Finset C) (ts : t ≤ 1/40) (tiny : η ≤ t/10000)
    (upper : (k:ℝ) ≤ 0.8*d) (fA : (F.card:ℝ) ≤ η*d) (fB : (H.card:ℝ) ≤ η*d) :
    k + F.card + H.card + 2*(d/16) ≤ d+2 := by
  have enough : 100*(k + F.card + H.card) ≤ 81*d := by
    have dn := Nat.cast_nonneg (α := ℝ) d
    exact_mod_cast (show 100*((k:ℝ) + F.card + H.card) ≤ 81*d by
      linarith only [upper,fA,fB,dn,mul_le_mul_of_nonneg_right tiny dn,
        mul_le_mul_of_nonneg_right ts dn])
  omega

end MultiTotal.FixedColor.Paired

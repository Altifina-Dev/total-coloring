import MultiSlot.PairedCounts

/-!
# Room for designations and the two sets of additional colors

The half-unit rounding is allowed in either direction. A nonempty
exclusion set needs the lower bound on the discrepancy mass.
-/

namespace MultiTotal.Slots.Paired

open Finset

variable {d g m n k t l : ℕ} {η : ℝ} {C : Type}

structure Budget (d g m t l : ℕ) (F : Finset C) : Prop where
  designate : l + F.card*(2*g) ≤ t
  small : (l:ℝ) ≤ 0.29*d
  fit : l ≤ m
  fill : m-l ≤ 7*(d/6)
  many : 0.18*d ≤ ((m-l:ℕ):ℝ)

theorem budget (F : Finset C) (big : 100 ≤ d) (gg : 7 ≤ g) (en : 0 ≤ η)
    (tiny : η ≤ 1/100000) (size : 0.49*d ≤ (m:ℝ) ∧ (m:ℝ) ≤ 1.01*d)
    (diff : |(m:ℝ)-n| ≤ η*d) (upper : (k:ℝ) ≤ 0.5601*d)
    (few : (F.card:ℝ) ≤ 200*η*d) (lower : F.Nonempty → 1000*(g:ℝ)*η*d ≤ k)
    (count : t+n = k+m) (round : 2*l ≤ t+1) : Budget d g m t l F := by
  have eq : (t:ℝ)+n = k+(m:ℝ) := by exact_mod_cast count
  have large : 100 ≤ (d:ℝ) := by exact_mod_cast big
  have rounded : 2*(l:ℝ) ≤ t+1 := by exact_mod_cast round
  have small : (l:ℝ) ≤ 0.29*d := by
    linarith only [rounded,eq,(abs_le.mp diff).2,upper,large,
      mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg (α := ℝ) d)]
  have fit : l ≤ m := by
    exact_mod_cast (show (l:ℝ) ≤ m by linarith only [small,size.1,large])
  refine ⟨?_,small,fit,?_,?_⟩
  · by_cases hf : F.Nonempty
    · have ge : 1 ≤ (g:ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
      have pay : 2*((F.card:ℝ)*(2*g)) ≤ t := by
        linarith only [eq,(abs_le.mp diff).1,lower hf,
          mul_le_mul_of_nonneg_right few (show 0 ≤ 2*(g:ℝ) by positivity),
          mul_le_mul_of_nonneg_right ge (show 0 ≤ η*d by positivity),
          show 0 ≤ η*d by positivity]
      have : 2*(F.card*(2*g)) ≤ t := by exact_mod_cast pay
      omega
    · rw [not_nonempty_iff_eq_empty.mp hf,card_empty,zero_mul,add_zero]
      omega
  · have le : 100*m ≤ 101*d := by
      exact_mod_cast (show 100*(m:ℝ) ≤ 101*d by linarith only [size.2])
    omega
  · rw [Nat.cast_sub fit]
    linarith only [small,size.1,large]

theorem space (F H : Finset C) (tiny : η ≤ 1/100000) (upper : (k:ℝ) ≤ 0.5601*d)
    (fA : (F.card:ℝ) ≤ 200*η*d) (fB : (H.card:ℝ) ≤ 200*η*d) :
    k + F.card + H.card + 2*(d/6) ≤ d+2 := by
  have enough : 100*(k + F.card + H.card) ≤ 57*d := by
    have dn := Nat.cast_nonneg (α := ℝ) d
    exact_mod_cast (show 100*((k:ℝ) + F.card + H.card) ≤ 57*d by
      linarith only [upper,fA,fB,dn,mul_le_mul_of_nonneg_right tiny dn])
  omega

end MultiTotal.Slots.Paired

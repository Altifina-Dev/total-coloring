import TotalColoring.RoundAvoid
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-! Independent deletion with rate d⁻⁶. A short set with at least k
deletions contains a fully deleted k-subset. A long set has at least
d² expected deletions. -/

namespace TotalColoring.Round.Deletion

open Finset Selection Real
noncomputable section

variable {d k : ℕ}

def rate (d : ℕ) := 1 / (d : ℝ) ^ 6

theorem unit (hd : 4 ≤ d) : 0 ≤ rate d ∧ rate d ≤ 1 := by
  have one : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  exact ⟨by unfold rate; positivity, div_le_one_of_le₀ (one_le_pow₀ one) (by positivity)⟩

def draw (P : Type) (hd : 4 ≤ d) : Source P Bool where
  atom _ := bitMass (rate d)
  nonneg _ b := by
    cases b
    · exact sub_nonneg.mpr (unit hd).2
    · exact (unit hd).1
  total _ := by simp [bitMass]

variable {P : Type} [Fintype P] [DecidableEq P]

theorem short (hd : 4 ≤ d) (k : ℕ) (s : Finset P) (small : s.card ≤ d ^ 3) :
    (draw P hd).law.prob (fun f => k ≤ (s.filter fun i => f i).card) *
      (d : ℝ) ^ k ≤ 1 := by
  have one : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have dp := zero_lt_one.trans_le one
  have rn := (unit hd).1
  have bound : (draw P hd).law.prob (fun f => k ≤ (s.filter fun i => f i).card) ≤
      ((s.powersetCard k).card : ℝ) * rate d ^ k := by
    refine ((draw P hd).law.finite_cover _ (s.powersetCard k) (fun u => pattern u ∅) ?_).trans ?_
    · intro f h
      obtain ⟨u, sub, size⟩ := exists_subset_card_eq h
      exact ⟨u, mem_powersetCard.mpr ⟨sub.trans (filter_subset _ _), size⟩,
        fun i hi => (mem_filter.mp (sub hi)).2, by simp⟩
    · rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro u hu
      change (bernoulli (fun _ : P => rate d) (fun _ => unit hd)).prob (pattern u ∅) ≤ _
      rw [bernoulli_pattern _ _ _ _ (by simp), prod_empty, mul_one, prod_const,
        (mem_powersetCard.mp hu).2]
  have count : ((s.powersetCard k).card : ℝ) ≤ ((d : ℝ) ^ 3) ^ k := by
    rw [card_powersetCard]
    exact_mod_cast (Nat.choose_le_pow s.card k).trans (Nat.pow_le_pow_left small k)
  have base : (d : ℝ) ^ 3 * rate d * d ≤ 1 := by
    rw [show (d : ℝ) ^ 3 * rate d * d = (d : ℝ) ^ 4 / d ^ 6 by unfold rate; ring,
      div_le_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ one (by decide)
  calc
    _ ≤ (((d : ℝ) ^ 3) ^ k * rate d ^ k) * d ^ k := by
      exact mul_le_mul_of_nonneg_right
        (bound.trans (mul_le_mul_of_nonneg_right count (pow_nonneg rn _))) (by positivity)
    _ = ((d : ℝ) ^ 3 * rate d * d) ^ k := by rw [mul_pow, mul_pow]
    _ ≤ 1 := pow_le_one₀ (by positivity) base

theorem long (hd : 4 ≤ d) (kd : k ≤ d) (s : Finset P) (big : d ^ 8 ≤ s.card) :
    (draw P hd).law.prob (pattern ∅ s) * (d : ℝ) ^ k ≤ 1 := by
  have dp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have size : (d : ℝ) ^ 8 ≤ s.card := by exact_mod_cast big
  have many : (d : ℝ) ^ 2 ≤ s.card * rate d := by
    rw [rate, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), ← pow_add]
    exact size
  have miss : 1 - rate d ≤ exp (-rate d) := by
    linarith only [Real.add_one_le_exp (-rate d)]
  have poly : (d : ℝ) ^ k ≤ exp (k * (d : ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ dp.le (by linarith only [Real.add_one_le_exp (d : ℝ)]) k
  change (bernoulli (fun _ : P => rate d) (fun _ => unit hd)).prob (pattern ∅ s) * _ ≤ _
  rw [bernoulli_pattern _ _ _ _ (by simp), prod_empty, one_mul, prod_const]
  refine (mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr (unit hd).2) miss s.card)
    poly (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
  have le : (k : ℝ) ≤ d := by exact_mod_cast kd
  linarith only [many, mul_le_mul_of_nonneg_right le dp.le]

end
end TotalColoring.Round.Deletion

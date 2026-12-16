import MultiMain.StageMeans

/-! A multiplicity of k contributes once to each of the first k levels.
Summing the miss tests over the levels charges their additive error at most μ times. -/

namespace MultiTotal.Restore

open Finset

variable {V : Type} (R : Finset V) (c m : V → ℕ) {μ : ℕ} {r e : ℝ}

def level (i : ℕ) : Finset V := R.filter fun x => i < c x

private theorem level_expand {N : Type} [AddCommMonoid N] (f : V → N)
    (cap : ∀ x ∈ R, c x ≤ μ) :
    (∑ i ∈ range μ, ∑ x ∈ level R c i, f x) = ∑ x ∈ R, c x • f x := by
  simp only [level,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have eq : (range μ).filter (fun i => i < c x) = range (c x) := by
    ext i
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun hi => hi.trans_le (cap x hx)
  rw [← sum_filter,eq,sum_const,card_range]

theorem level_sum (cap : ∀ x ∈ R, c x ≤ μ) :
    (∑ i ∈ range μ, (level R c i).card) = ∑ x ∈ R, c x := by
  simpa only [sum_const,smul_eq_mul,mul_one] using level_expand R c (fun _ => (1:ℕ)) cap

theorem level_weight (cap : ∀ x ∈ R, c x ≤ μ) :
    (∑ i ∈ range μ, ∑ x ∈ level R c i, (m x:ℝ)) = ∑ x ∈ R, (m x:ℝ) * c x := by
  rw [level_expand R c (fun x => (m x:ℝ)) cap]
  exact sum_congr rfl fun x _ => (nsmul_eq_mul _ _).trans (mul_comm _ _)

theorem level_bound (cap : ∀ x ∈ R, c x ≤ μ)
    (test : ∀ i ∈ range μ, (∑ x ∈ level R c i, (m x:ℝ)) ≤ r * (level R c i).card + e) :
    (∑ x ∈ R, (m x:ℝ) * c x) ≤ r * (∑ x ∈ R, c x : ℕ) + μ * e := by
  rw [← level_weight R c m cap]
  refine (sum_le_sum test).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,level_sum R c cap,sum_const,
    nsmul_eq_mul,card_range]

theorem level_total [Fintype V] (cap : ∀ x ∈ R, c x ≤ μ)
    (test : ∀ i ∈ range μ, (∑ x ∈ level R c i, (m x:ℝ)) ≤ r * (level R c i).card + e)
    (off : ∀ x, x ∉ R → m x = 0) :
    (∑ x, (m x:ℝ) * c x) ≤ r * (∑ x ∈ R, c x : ℕ) + μ * e := by
  refine le_trans (le_of_eq ?_) (level_bound R c m cap test)
  exact (sum_subset (subset_univ R) fun x _ hx => by simp [off x hx]).symm

end MultiTotal.Restore

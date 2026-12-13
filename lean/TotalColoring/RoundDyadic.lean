import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-! Simultaneous approximation of all event probabilities by a uniform
sample on the support. Assign unused indices to one positive atom. -/

namespace TotalColoring.Round

open Finset
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

private theorem realize {N : ℕ} (r : A → ℕ) (size : ∑ x, r x = N) :
    ∃ f : Fin N → A, (∀ i, 0 < r (f i)) ∧ ∀ S : Finset A,
      (univ.filter fun i => f i ∈ S).card = ∑ x ∈ S, r x := by
  let e : Fin N ≃ Σ x, Fin (r x) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma]
    simpa using size.symm)
  refine ⟨fun i => (e i).1, fun i => Nat.zero_lt_of_lt (e i).2.isLt, ?_⟩
  intro S
  rw [card_filter]
  refine (e.sum_comp (fun y => if y.1 ∈ S then 1 else (0 : ℕ))).trans ?_
  rw [Fintype.sum_sigma, ← Fintype.sum_ite_mem S r]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ S <;> simp [hx]

private theorem sample (p : A → ℝ) (nn : ∀ x, 0 ≤ p x) (total : ∑ x, p x = 1)
    {N : ℕ} (pos : 0 < (N : ℝ)) {ε : ℝ} (large : (Fintype.card A : ℝ) ≤ (N : ℝ) * ε) :
    ∃ f : Fin N → A, (∀ i, 0 < p (f i)) ∧ ∀ S : Finset A,
      |((univ.filter fun i => f i ∈ S).card : ℝ) / N - ∑ x ∈ S, p x| ≤ ε := by
  let k (x : A) := ⌊(N : ℝ) * p x⌋₊
  have loss (S : Finset A) :
      0 ≤ (N : ℝ) * (∑ x ∈ S, p x) - ((∑ x ∈ S, k x : ℕ) : ℝ) ∧
      (N : ℝ) * (∑ x ∈ S, p x) - ((∑ x ∈ S, k x : ℕ) : ℝ) ≤ (Fintype.card A : ℝ) := by
    rw [mul_sum, Nat.cast_sum, ← sum_sub_distrib]
    constructor
    · exact sum_nonneg fun x _ => sub_nonneg.mpr (Nat.floor_le (mul_nonneg pos.le (nn x)))
    · calc
        _ ≤ ∑ _x ∈ S, (1 : ℝ) := by
          apply sum_le_sum
          intro x _
          exact (sub_le_iff_le_add.mpr (by rw [add_comm]; exact (Nat.lt_floor_add_one _).le))
        _ = (S.card : ℝ) := by simp
        _ ≤ (Fintype.card A : ℝ) := by exact_mod_cast card_le_univ S
  have alloc := loss univ
  rw [total, mul_one] at alloc
  have le : ∑ x, k x ≤ N := by exact_mod_cast sub_nonneg.mp alloc.1
  let spare := N - ∑ x, k x
  have cap : (spare : ℝ) ≤ (Fintype.card A : ℝ) := by
    rw [show (spare : ℝ) = _ from Nat.cast_sub le]
    exact alloc.2
  obtain ⟨a, _, pa⟩ := exists_ne_zero_of_sum_ne_zero (total.trans_ne one_ne_zero)
  let r (x : A) := k x + if x = a then spare else 0
  have size : ∑ x, r x = N := by
    unfold r
    rw [sum_add_distrib]
    simp [spare, Nat.add_sub_of_le le]
  obtain ⟨f, active, count⟩ := realize r size
  refine ⟨f, ?_, ?_⟩
  · intro i
    by_contra! h
    have zero := le_antisymm h (nn (f i))
    have ne : f i ≠ a := by rintro eq; exact pa (eq ▸ zero)
    simpa [r, k, zero, ne] using active i
  · intro S
    have add : ∑ x ∈ S, r x = (∑ x ∈ S, k x) + if a ∈ S then spare else 0 := by
      unfold r
      rw [sum_add_distrib, sum_ite_eq']
    have bump : ((if a ∈ S then spare else 0 : ℕ) : ℝ) ≤ (Fintype.card A : ℝ) := by
      split
      · exact cap
      · simp
    have z := Nat.cast_nonneg (α := ℝ) (if a ∈ S then spare else 0)
    rw [count S, add, Nat.cast_add, abs_le, le_sub_iff_add_le, le_div_iff₀ pos,
      sub_le_iff_le_add, div_le_iff₀ pos]
    constructor <;> linarith only [(loss S).1, (loss S).2, large, bump, z]

theorem dyadic (p : A → ℝ) (nn : ∀ x, 0 ≤ p x) (total : ∑ x, p x = 1)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ f : Fin (2 ^ m) → A, (∀ i, 0 < p (f i)) ∧
      ∀ S : Finset A, |((univ.filter fun i => f i ∈ S).card : ℝ) / 2 ^ m -
        ∑ x ∈ S, p x| ≤ ε := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((Fintype.card A : ℝ) / ε)
    (show (1 : ℝ) < 2 by norm_num)
  refine ⟨n, fun m hm => ?_⟩
  have large : (Fintype.card A : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) * ε := by
    rw [← div_le_iff₀ pos, Nat.cast_pow, Nat.cast_ofNat]
    exact hn.le.trans (pow_le_pow_right₀ (by norm_num) hm)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using sample p nn total (by positivity) large

end
end TotalColoring.Round

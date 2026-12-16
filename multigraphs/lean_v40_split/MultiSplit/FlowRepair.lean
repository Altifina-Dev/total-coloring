import MultiSplit.FlowRestore

/-!
Rescale the reserve arcs at one high vertex by the same fraction.
The deviation on any subset of its row is at most the initial degree
error. The error on a representative row uses the lower bound on
the size of each incident high row.
-/

namespace MultiTotal.Division

open Finset Factor
open scoped Classical

variable {V E I : Type}

private theorem row_subset (u : E → V) (R : Finset E) (i : V) : row u R i ⊆ R :=
  filter_subset _ _

private theorem row_value (u : E → V) (R : Finset E) (i : V) (e : E)
    (he : e ∈ row u R i) : u e = i := (mem_filter.mp he).2

private theorem fraction_cost (x : E → ℝ) (p B : ℝ) (Y : Finset E)
    (bound : ∀ e ∈ Y, |x e - p| ≤ B) :
    |(∑ e ∈ Y, x e) - p * Y.card| ≤ B * Y.card := by
  have eq : ∑ _e ∈ Y, p = p * Y.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [← eq, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum bound).trans_eq
    (by rw [sum_const, nsmul_eq_mul, mul_comm]))

theorem repair [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [DecidableEq E]
    (R : Finset E) (u v : E → V) (label : E → I) (f : V → ℕ)
    {p z A : ℝ} {k : ℕ} (kp : 0 < k) (zp : 0 < z) (an : 0 ≤ A)
    (fits : ∀ i, f i ≤ (row u R i).card)
    (near : ∀ i, |(f i : ℝ) - p * (row u R i).card| ≤ A)
    (large : ∀ e ∈ R, z * k ≤ ((row u R (u e)).card : ℝ))
    (cap : ∀ j, (row v R j).card ≤ k) :
    ∃ C ⊆ R, (∀ i, (row u C i).card = f i) ∧
      (∀ j, |((row v C j).card : ℝ) - p * (row v R j).card| ≤ 1 + A/z) ∧
      (∀ i j, |((row v (row u C i) j).card : ℝ) - p * (row v (row u R i) j).card| ≤ 1 + A) ∧
      ∀ i (D : Finset I), |(((row u C i).filter fun e => label e ∈ D).card : ℝ) -
        p * ((row u R i).filter fun e => label e ∈ D).card| ≤ (Fintype.card I : ℝ) + A := by
  let w (i) := (f i : ℝ) / (row u R i).card
  let x (e) := w (u e)
  have pay (i) : w i * (row u R i).card = f i := by
    by_cases zero : (row u R i).card = 0
    · have h : f i = 0 := Nat.eq_zero_of_le_zero ((fits i).trans_eq zero)
      simp [zero,h]
    · exact div_mul_cancel₀ _ (by exact_mod_cast zero)
  have cost (i) : |w i - p| * (row u R i).card ≤ A := by
    have eq := abs_mul (w i - p) ((row u R i).card : ℝ)
    have ab : |((row u R i).card : ℝ)| = (row u R i).card :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [ab, sub_mul, pay] at eq
    exact eq.ge.trans (near i)
  have same (i) (e) (he : e ∈ row u R i) : x e = w i :=
    congrArg w (row_value u R i e he)
  have source (i) (Y : Finset E) (sub : Y ⊆ row u R i) :
      |(∑ e ∈ Y, x e) - p * Y.card| ≤ A := by
    refine (fraction_cost x p |w i - p| Y (fun e he => by rw [same i e (sub he)])).trans ?_
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub))
      (abs_nonneg _)).trans (cost i)
  have pos : (0 : ℝ) < k := by exact_mod_cast kp
  have room := mul_pos zp pos
  have representative (j) : |(∑ e ∈ row v R j, x e) - p * (row v R j).card| ≤ A/z := by
    apply (fraction_cost x p (A / (z * k)) (row v R j) ?_).trans
    · apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cap j))
        (div_nonneg an room.le)).trans
      rw [← div_div, div_mul_cancel₀ _ pos.ne']
    · intro e he
      apply (le_div_iff₀ room).mpr
      exact (mul_le_mul_of_nonneg_left (large e (row_subset v R j he))
        (abs_nonneg _)).trans (cost (u e))
  have nn (e) (_ : e ∈ R) : 0 ≤ x e :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hi (e) (he : e ∈ R) : x e ≤ 1 :=
    (div_le_one (room.trans_le (large e he))).mpr (Nat.cast_le.mpr (fits _))
  have sum (i) : ∑ e ∈ row u R i, x e = (f i : ℝ) := by
    rw [sum_congr rfl (same i), sum_const, nsmul_eq_mul, mul_comm, pay]
  obtain ⟨C,sub,high,reps,pairs,classes⟩ := restore R u v label x f nn hi sum
  refine ⟨C,sub,high,fun j => ?_,fun i j => ?_,fun i D => ?_⟩
  · exact (abs_sub_le _ _ _).trans (add_le_add (reps j) (representative j))
  · exact (abs_sub_le _ _ _).trans (add_le_add (pairs i j)
      (source i _ (row_subset v _ j)))
  · exact (abs_sub_le _ _ _).trans (add_le_add (classes i D)
      (source i _ (filter_subset _ _)))

end MultiTotal.Division

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Initial quotas for late palette division. Scaling light contacts by
k/ν gives reciprocal bounds on the sum at each vertex and the size of
each individual contribution. Both slots of every vertex are charged. -/

namespace TotalColoring.Kempe

open Finset
noncomputable section

variable {I W : Type}

def lightWeight (weight : I → W → ℝ) (k : ℕ) (ν θ : ℝ) (i : I) (x : W) :=
  (k : ℝ) / ν * (if weight i x ≤ θ then weight i x else 0)

private theorem initial_quota {K ν β d g B p : ℝ} (pos : 0 < ν)
    (hk : 0 ≤ K) (hb : 0 ≤ β) (hd : 0 ≤ d) (big : 0 < B)
    (tiny : β ≤ g * ν / (512 * B)) (palette : g * β * d / 32 ≤ p * B) :
    4 * (K / ν) * β ^ 2 * d ≤ K / 4 * p := by
  have cmp : 16 * β ^ 2 * d ≤ ν * p := by
    apply le_of_mul_le_mul_right _ big
    have low := (le_div_iff₀ (by positivity)).mp tiny
    linarith only [mul_le_mul_of_nonneg_right low (mul_nonneg hb hd),
      mul_le_mul_of_nonneg_left palette pos.le]
  calc
    _ = K / (4 * ν) * (16 * β ^ 2 * d) := by ring
    _ ≤ K / (4 * ν) * (ν * p) := mul_le_mul_of_nonneg_left cmp (by positivity)
    _ = _ := by field_simp

variable [Fintype W]

theorem light_budget [Fintype I] (J : SimpleGraph W) [DecidableRel J.Adj]
    (weight : I → W → ℝ) (k : ℕ) (ν θ : ℝ) {n d : ℕ} {β : ℝ}
    (hk : 1 ≤ k) (pos : 0 < ν) (small : ν ≤ 1) (hb : 0 < β)
    (height : θ ≤ (ν / (k : ℝ)) ^ 2)
    (tiny : β ≤ (10 : ℝ) ^ (-13 : ℤ) * ν / (512 * 2 ^ ((k + 1) ^ 3)))
    (palette : (10 : ℝ) ^ (-13 : ℤ) * β * d / 32 ≤ 2 ^ (n + (k + 1) ^ 3))
    (nn : ∀ i x, 0 ≤ weight i x) (rows : ∀ x, ∑ i, weight i x ≤ 1)
    (deg : ∀ x, (J.degree x : ℝ) ≤ β ^ 2 * d)
    (mass : ∀ i, ∑ x, weight i x ≤ 2 * β ^ 2 * d) :
    let a := lightWeight weight k ν θ
    let A := (k : ℝ) / ν
    let R := (k : ℝ) / 4 * 2 ^ n
    1 ≤ A ∧ (∀ i x, 0 ≤ a i x) ∧ (∀ x, ∑ i, a i x ≤ A) ∧
      (∀ i x, a i x ≤ 1 / A) ∧ (∀ x, 2 * (J.degree x : ℝ) ≤ R) ∧
      ∀ i, 2 * (∑ x, a i x) ≤ R := by
  intro a A R
  have large : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have kp := zero_lt_one.trans_le large
  have hA : 1 ≤ A := (one_le_div pos).mpr (small.trans large)
  have ap := zero_lt_one.trans_le hA
  have each (i : I) (x : W) : 0 ≤ a i x ∧ a i x ≤ A * weight i x := by
    have hw := nn i x
    change 0 ≤ A * (if weight i x ≤ θ then weight i x else 0) ∧
      A * (if weight i x ≤ θ then weight i x else 0) ≤ A * weight i x
    split
    · exact ⟨by positivity, le_rfl⟩
    · rw [mul_zero]
      exact ⟨le_rfl, by positivity⟩
  have budget : 4 * A * β ^ 2 * d ≤ R := by
    rw [pow_add] at palette
    exact initial_quota pos kp.le hb.le (Nat.cast_nonneg _) (by positivity) tiny palette
  refine ⟨hA, fun i x => (each i x).1, ?_, ?_, ?_, ?_⟩
  · intro x
    refine (sum_le_sum (fun i _ => (each i x).2)).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right ap.le (rows x)
  · intro i x
    unfold a lightWeight
    split
    next h =>
      refine (mul_le_mul_of_nonneg_left (h.trans height) ap.le).trans_eq ?_
      unfold A
      field_simp
    next =>
      rw [mul_zero]
      exact div_nonneg zero_le_one ap.le
  · intro x
    apply le_trans _ budget
    linarith only [deg x, mul_le_mul_of_nonneg_right hA
      (show 0 ≤ β ^ 2 * d by positivity), show 0 ≤ β ^ 2 * d by positivity]
  · intro i
    have sum : (∑ x, a i x) ≤ A * (2 * β ^ 2 * d) := by
      refine (sum_le_sum (fun x _ => (each i x).2)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mass i) ap.le
    linarith only [sum, budget]

variable (weight : I → W → ℝ) (k : ℕ) (ν θ : ℝ) (hk : 1 ≤ k) (pos : 0 < ν)
    {C : Type} [DecidableEq C] (f : W → C) (i : I) (c : C)

include hk pos

theorem light_rescale
    (bound : (∑ x, if f x = c then lightWeight weight k ν θ i x else 0) ≤ (k : ℝ) / 2) :
    (∑ x, if f x = c then (if weight i x ≤ θ then weight i x else 0) else 0) ≤ ν / 2 := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  apply le_of_mul_le_mul_left _ (div_pos kp pos)
  rw [mul_sum, show (k : ℝ) / ν * (ν / 2) = k / 2 by field_simp]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) bound
  intro x _
  by_cases hit : f x = c <;> simp [hit, lightWeight]

theorem light_rescale_filter
    (bound : (∑ x, if f x = c then lightWeight weight k ν θ i x else 0) ≤ (k : ℝ) / 2) :
    (∑ x ∈ univ.filter (fun x => f x = c), if weight i x ≤ θ then weight i x else 0) ≤ ν / 2 := by
  rw [sum_filter]
  exact light_rescale weight k ν θ hk pos f i c bound

end
end TotalColoring.Kempe

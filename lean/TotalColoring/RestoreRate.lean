import TotalColoring.RestoreRequests
import TotalColoring.RestorePrune

/-! A test on directed edges is measured by a family of vertex
tests, counting each source with its multiplicity. For the two
directions of a boundary these will be rows and level sets. -/

namespace TotalColoring.Restore

open Finset Split Round
open scoped Classical
noncomputable section

variable {V : Type} {A : Finset (Finset V)} {P : Finset (V × V)}
    {d N j t r : ℕ} {L γ m : ℝ} {G : SimpleGraph V} {J : Fin r → SimpleGraph V}

def Measured (A : Finset (Finset V)) (P : Finset (V × V)) (m : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (S : I → Finset V), (Fintype.card I : ℝ) ≤ m ∧
    (∀ i, S i ∈ A ∨ S i = ∅) ∧
    ∀ f : V → ℝ, (∑ e ∈ P, f e.1) = ∑ i, ∑ x ∈ S i, f x

def rate (d N r : ℕ) (γ : ℝ) :=
  ((r : ℝ) * (d / (N : ℝ)) + 17 * err d) / (γ * d / 3)

theorem rate_nonneg (d N r : ℕ) (gp : 0 < γ) : 0 ≤ rate d N r γ := by
  unfold rate err
  positivity

theorem rate_bound (dp : 0 < d) (np : 0 < N) (rn : r ≤ N) (gp : 0 < γ) :
    rate d N r γ ≤ 54 / γ := by
  have one : (1 : ℝ) ≤ d := by exact_mod_cast dp
  have e : err d ≤ d := by
    simpa only [err, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one
      (show (3:ℝ) / 4 ≤ 1 by norm_num)
  have main : (r : ℝ) * (d / (N : ℝ)) ≤ d := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rn) (by positivity)
  rw [rate, div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ gp]
  exact (mul_le_mul_of_nonneg_right (show (r : ℝ) * (d / (N : ℝ)) + 17 * err d ≤
    18 * d by linarith only [e, main]) gp.le).trans_eq (by ring)

theorem Measured.bound [Fintype V] (meas : Measured A P m) (h : Picked G A d N j t r L J)
    {b : ℝ} (pos : 0 < b) :
    budget (requests J) b P ≤ ((r : ℝ) * (P.card / (N : ℝ)) + m * (17 * err d)) / b := by
  obtain ⟨I, inst, S, size, test, eq⟩ := meas
  have count := eq (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at count
  have upper (i : I) : (∑ x ∈ S i, (requests J x : ℝ)) ≤
      r * ((S i).card / (N : ℝ)) + 17 * err d := by
    rcases test i with hs | hs
    · linarith only [(abs_le.mp (h.requests_near hs)).2]
    · rw [hs, sum_empty]
      unfold err
      positivity
  simp only [budget, div_eq_mul_inv, ← sum_mul]
  rw [eq (fun x => (requests J x : ℝ)), count, ← div_eq_mul_inv, ← div_eq_mul_inv,
    ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ pos.le
  apply (sum_le_sum (s := univ) (fun i _ => upper i)).trans
  simp only [sum_add_distrib, ← mul_sum, div_eq_mul_inv, ← sum_mul, sum_const,
    card_univ, nsmul_eq_mul]
  have pos' : 0 ≤ 17 * err d := by unfold err; positivity
  linarith only [mul_le_mul_of_nonneg_right size pos']

theorem Measured.cap [Fintype V] (meas : Measured A P m) (h : Picked G A d N j t r L J)
    (dp : 0 < d) (gp : 0 < γ) (sz : (P.card : ℝ) ≤ m * d) :
    budget (requests J) (γ * d / 3) P ≤ m * rate d N r γ := by
  refine (meas.bound h (by positivity : 0 < γ * d / 3)).trans ?_
  rw [rate, ← mul_div_assoc m]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right sz
    (Nat.cast_nonneg (α := ℝ) N)) (Nat.cast_nonneg (α := ℝ) r)
  simp only [div_eq_mul_inv] at this ⊢
  linarith only [this]

end
end TotalColoring.Restore

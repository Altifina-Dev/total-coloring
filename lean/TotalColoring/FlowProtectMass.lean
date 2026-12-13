import TotalColoring.FlowProtectCoef

/-! Sum the protection charges in two directions. Fixing the
protected vertex controls expected loss. Fixing the transfer endpoint
controls how much one outcome contributes across tests. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)

private theorem protect_exchange (f : V → ℝ) :
    (∑ y ∈ S, ∑ v ∈ D.protectNear h y, f v) =
      ∑ v ∈ S, ((D.protectNear h v).card : ℝ) * f v := by
  calc
    _ = ∑ y ∈ S, ∑ v ∈ S, if v ∈ D.protectNear h y then f v else 0 := by
      apply sum_congr rfl
      intro y _
      rw [sum_ite_mem, inter_eq_right.mpr (D.protectNear_sub h y)]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v hv
      calc
        _ = ∑ y ∈ S, if y ∈ D.protectNear h v then f v else 0 := by
          apply sum_congr rfl
          intro y hy
          simp only [D.protectNear_flip h hv hy]
        _ = _ := by
          rw [sum_ite_mem, inter_eq_right.mpr (D.protectNear_sub h v), sum_const, nsmul_eq_mul]

theorem protect_row (x : V) (hx : x ∈ S) (c : C) :
    ∑ y ∈ S, D.protectCoef h x c y ≤
      (2 * (d:ℝ) + Fintype.card C) / Fintype.card C := by
  have one : (∑ y ∈ S, if x ∈ D.protectNear h y then (1:ℝ) else 0) ≤ d := by
    refine le_trans (le_of_eq ?_) (D.protectNear_size h x hx)
    calc
      _ = ∑ y ∈ S, if y ∈ D.protectNear h x then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro y hy
        simp only [D.protectNear_flip h hx hy]
      _ = _ := by
        rw [sum_ite_mem, inter_eq_right.mpr (D.protectNear_sub h x), sum_const,
          nsmul_eq_mul, mul_one]
  have two : (∑ y ∈ S, ∑ v ∈ D.protectNear h y, mass D.weights c x v) ≤ d := by
    rw [D.protect_exchange h (mass D.weights c x)]
    refine le_trans ?_ (mul_le_of_le_one_right (Nat.cast_nonneg d) (D.protect_mass_le c x S))
    rw [mul_sum]
    exact sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_right (D.protectNear_size h v hv) (D.protect_mass_nn c x v)
  have three : (∑ y ∈ S, ∑ k, mass D.weights k x y) ≤ (Fintype.card C : ℝ) := by
    rw [sum_comm]
    simpa using sum_le_sum (s := univ) (fun k _ => D.protect_mass_le k x S)
  simp only [protectCoef, protectLocal, div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (by linarith only [one, two, three]) (by positivity)

theorem protect_total (rd : Fintype.card C ≤ d) (x : V) (hx : x ∈ S) :
    ∑ c, ∑ y ∈ S, D.protectCoef h x c y ≤ 3 * d := by
  refine (sum_le_sum (s := univ) (fun c _ => D.protect_row h x hx c)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card C) with empty | pos
  · rw [empty, Nat.cast_zero, zero_mul]
    positivity
  · rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr pos : (0:ℝ) < Fintype.card C).ne']
    linarith only [(Nat.cast_le (α := ℝ)).mpr rd]

theorem protect_column (c : C) (y : V) (hy : y ∈ S) :
    ∑ x ∈ S, D.protectCoef h x c y ≤ (2 * (d:ℝ) + Fintype.card C) / Fintype.card C := by
  have one : (∑ x ∈ S, if x ∈ D.protectNear h y then (1:ℝ) else 0) ≤ d := by
    rw [sum_ite_mem, inter_eq_right.mpr (D.protectNear_sub h y), sum_const, nsmul_eq_mul,
      mul_one]
    exact D.protectNear_size h y hy
  have mass_bound (k : C) (v : V) (hv : v ∈ S) : ∑ x ∈ S, mass D.weights k x v ≤ 1 := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (D.protect_mass_le k v S)
    exact fun x hx => D.symmetric k x hx v hv
  have two : (∑ x ∈ S, ∑ v ∈ D.protectNear h y, mass D.weights c x v) ≤ d := by
    rw [sum_comm]
    refine le_trans (sum_le_sum fun v hv =>
      mass_bound c v (D.protectNear_sub h y hv)) ?_
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact D.protectNear_size h y hy
  have three : (∑ x ∈ S, ∑ k, mass D.weights k x y) ≤ (Fintype.card C : ℝ) := by
    rw [sum_comm]
    simpa using sum_le_sum (s := univ) (fun k _ => mass_bound k y hy)
  simp only [protectCoef, protectLocal, div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (by linarith only [one, two, three]) (by positivity)

theorem protect_incidence (half : d ≤ 2 * Fintype.card C) (c : C) (y : V) (hy : y ∈ S) :
    ∑ x ∈ S, D.protectCoef h x c y ≤ 5 := by
  have rp : (0:ℝ) < Fintype.card C := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨c⟩)
  have le : (d:ℝ) ≤ 2 * Fintype.card C := by exact_mod_cast half
  exact (D.protect_column h c y hy).trans ((div_le_iff₀ rp).mpr (by linarith only [le]))

end
end TotalColoring.Oriented.System

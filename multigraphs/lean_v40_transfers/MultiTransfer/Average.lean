import MultiTransfer.Cost

/-! The three terms of (walk:avg) are counted separately, including
when the waiting vertex itself is a terminal. The scalar test for
this vertex suffices by subadditivity over the terminal sets. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V]
    [Fintype C] {S : Finset V} {n d : ℕ} {τ₁ τ : ℝ}
    (D : System C S n (τ₁ / d) τ) (h : D.Screen)

def neighborsOf (U : C → Finset V) (c : C) := (U c).biUnion (D.guardNear h)

def averageLoss (U : C → Finset V) (x : V) :=
  (1 / (Fintype.card C : ℝ)) * ∑ c,
    ((if x ∈ D.neighborsOf h U c then (1:ℝ) else 0) +
      (∑ y ∈ D.neighborsOf h U c, mass D.weights c x y) +
      (∑ y ∈ univ.biUnion U, mass D.weights c x y))

private theorem loss_color (U : C → Finset V) (x : V) (c : C) :
    (if x ∈ D.neighborsOf h U c then (1:ℝ) else 0) +
      (∑ y ∈ D.neighborsOf h U c, mass D.weights c x y) +
      (∑ y ∈ univ.biUnion U, mass D.weights c x y) ≤
      (∑ y ∈ U c, D.guardLocal h x c y) + ∑ k, ∑ y ∈ U k, mass D.weights c x y := by
  have one : (if x ∈ D.neighborsOf h U c then (1:ℝ) else 0) ≤
      ∑ y ∈ U c, if x ∈ D.guardNear h y then 1 else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    split
    next hit =>
      obtain ⟨y, hy, hx⟩ := mem_biUnion.mp hit
      exact_mod_cast (card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hx⟩⟩ :
        0 < ((U c).filter fun y => x ∈ D.guardNear h y).card)
    · exact Nat.cast_nonneg _
  have two := protect_cover (D.neighborsOf h U c) (U c)
    (D.guardNear h) (mass D.weights c x) (D.protect_mass_nn c x)
    (fun _ ha => mem_biUnion.mp ha)
  have three := protect_cover (univ.biUnion U) univ U (mass D.weights c x)
    (D.protect_mass_nn c x) (fun _ ha => mem_biUnion.mp ha)
  simp only [guardLocal, sum_add_distrib]
  exact add_le_add (add_le_add one two) three

theorem average_bound (U : C → Finset V) (x : V)
    (test : ∑ c, ∑ y ∈ U c, D.guardCoef h x c y ≤ τ)
    (half : d ≤ 2 * Fintype.card C) : D.averageLoss h U x ≤ τ := by
  have pos : (0:ℝ) < Fintype.card C := Nat.cast_pos.mpr (by have := h.big; omega)
  rw [averageLoss,one_div, inv_mul_le_iff₀ pos]
  refine (sum_le_sum (s := univ) (fun c _ => D.loss_color h U x c)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left test (Nat.cast_nonneg _))
  rw [sum_add_distrib, sum_comm (f := fun c k => ∑ y ∈ U k, mass D.weights c x y),
    ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro c _
  rw [sum_comm, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [guardCoef, mul_div_cancel₀ _ pos.ne']

end
end TotalColoring.Oriented.System

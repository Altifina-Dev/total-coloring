import TotalColoring.RouteMenu

/-! Section 7. Charge every real transfer endpoint for the paths
it can exclude in its own color and for the paths ending there in all
colors. The charge is normalized by the number of colors. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)

def protectNear (y : V) : Finset V :=
  S.filter fun v => v ≠ y ∧ Sum.inl v ∈ (D.menu h).graph.closed (.inl y)

def protectEnds (U : C → Finset V) (c : C) : Finset V :=
  univ.biUnion U ∪ (U c).biUnion (D.protectNear h)

def protectLocal (x : V) (c : C) (y : V) :=
  (if x ∈ D.protectNear h y then (1:ℝ) else 0) +
    ∑ v ∈ D.protectNear h y, mass D.weights c x v

def protectCoef (x : V) (c : C) (y : V) :=
  (D.protectLocal h x c y + ∑ k, mass D.weights k x y) / Fintype.card C

theorem protectNear_sub (y : V) : D.protectNear h y ⊆ S := filter_subset _ _

theorem protectNear_flip {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    x ∈ D.protectNear h y ↔ y ∈ D.protectNear h x := by
  simp only [protectNear, mem_filter, hx, hy, true_and]
  exact ⟨fun p => ⟨p.1.symm, (D.menu h).closed_symm p.2⟩,
    fun p => ⟨p.1.symm, (D.menu h).closed_symm p.2⟩⟩

theorem protectNear_size (y : V) (hy : y ∈ S) : ((D.protectNear h y).card : ℝ) ≤ d := by
  let e := embed V C (Route V n)
  have hy' : e y ∈ (D.menu h).real := mem_map.mpr ⟨y, hy, rfl⟩
  have sub : (D.protectNear h y).map e ⊆ ((D.menu h).graph.closed (e y)).erase (e y) := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hz
    obtain ⟨_, ne, near⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨e.injective.ne ne, near⟩
  have le := card_le_card sub
  rw [card_map] at le
  have eq := card_erase_add_one ((D.menu h).refl (e y) hy')
  have bound : (((D.menu h).graph.closed (e y)).card : ℝ) ≤ d + 1 := (D.menu h).size (e y)
  have cmp := (Nat.cast_le (α := ℝ)).mpr ((Nat.add_le_add_right le 1).trans_eq eq)
  rw [Nat.cast_add, Nat.cast_one] at cmp
  linarith only [bound, cmp]

omit [Fintype C] [DecidableEq C] in
theorem protect_mass_nn (c : C) (x y : V) : 0 ≤ mass D.weights c x y :=
  sum_nonneg fun r _ => D.nonneg c x y r

omit [Fintype C] [DecidableEq C] in
theorem protect_mass_le (c : C) (x : V) (U : Finset V) : ∑ y ∈ U, mass D.weights c x y ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ U) fun y _ _ =>
    D.protect_mass_nn c x y).trans (D.upper c x)

theorem protectCoef_nn (x : V) (c : C) (y : V) : 0 ≤ D.protectCoef h x c y := by
  unfold protectCoef protectLocal
  exact div_nonneg (add_nonneg (add_nonneg (by split <;> norm_num)
    (sum_nonneg fun v _ => D.protect_mass_nn c x v))
    (sum_nonneg fun k _ => D.protect_mass_nn k x y)) (Nat.cast_nonneg _)

theorem protectCoef_cap (ht : 0 ≤ τ) (half : d ≤ 2 * Fintype.card C)
    (x : V) (c : C) (y : V) (hy : y ∈ S) :
    D.protectCoef h x c y ≤ 5 / d := by
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 5) h.big)
  have rp : (0:ℝ) < Fintype.card C := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨c⟩)
  have half' : (d:ℝ) ≤ 2 * Fintype.card C := by exact_mod_cast half
  have localBound : D.protectLocal h x c y ≤ 2 := by
    refine le_trans (add_le_add (show (if x ∈ D.protectNear h y then (1:ℝ) else 0) ≤ 1 by
      split <;> norm_num) (D.protect_mass_le c x _)) (by norm_num)
  have all := sum_le_sum (s := univ) (fun k _ => D.entry k x y hy)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ dp] at all
  rw [protectCoef, div_le_div_iff₀ rp dp]
  linarith only [all, half', mul_le_mul_of_nonneg_right localBound dp.le,
    mul_le_mul_of_nonneg_left (show τ₁ ≤ 1 by linarith only [ht, h.row]) rp.le]

end
end TotalColoring.Oriented.System

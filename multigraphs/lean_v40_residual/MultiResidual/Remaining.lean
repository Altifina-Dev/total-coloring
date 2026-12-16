import MultiResidual.Allowed
import MultiResidual.Charge
import MultiRows.Regular

/-! Estimates before discarding unused padding and before
identifying any vertices. The same marked names are used
for the lower degree and the induced upper bound. -/

namespace MultiTotal.Residual

open Finset Graph Physical TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E]

structure Remaining (G : Graph V E) (D A : Finset E) (W S : Finset V)
    (late d μ k n : ℕ) (g : ℝ) : Prop where
  marked : A ⊆ D
  thin : ∀ x y, (D ∩ G.bundle x y).card ≤ μ
  degree : ∀ x, (G.star D x).card + 1 ≤ late
  tiny : ∀ x ∉ W, ((G.star D x).card:ℝ) ≤ 1/(10*(μ:ℝ))*late/100
  spare : ∀ x ∈ W, x ∉ S → ((G.star D x).card:ℝ) ≤ (late:ℝ)-late/10
  compensation : ∀ x ∈ W, (k:ℝ)-1-6*(d:ℝ)^((7:ℝ)/8) ≤
    (late:ℝ) - (G.star D x).card + (G.star A x).card
  gap : ∀ Y ⊆ W, Y.card ≤ n →
    2*((G.inside Y ∩ A).card:ℝ) ≤ (1-g)*k*Y.card

theorem degree_bound {v late μ : ℕ} (mp : 0 < μ) (lp : 2 ≤ late)
    (h : (v:ℝ) ≤ 1/(10*(μ:ℝ))*late/100 ∨ (v:ℝ) ≤ (late:ℝ)-late/10) :
    v+1 ≤ late := by
  have pos : (0:ℝ) < late := by exact_mod_cast (show 0 < late by omega)
  have le : 1/(10*(μ:ℝ)) ≤ 1 := by
    have one : (1:ℝ) ≤ μ := by exact_mod_cast mp
    rw [div_le_iff₀ (by positivity)]
    linarith
  have lt : (v:ℝ) < late := by
    rcases h with l | l
    · linarith only [l,mul_le_mul_of_nonneg_right le pos.le,pos]
    · linarith only [l,pos]
  exact_mod_cast lt

variable {G : Graph V E} {D A : Finset E} {W S : Finset V}
    {late d μ k n : ℕ} {g : ℝ}

theorem Remaining.restrict (h : Remaining G D A W S late d μ k n g)
    {D' : Finset E} {W' : Finset V} (sub : D' ⊆ D) (sm : W' ⊆ W)
    (gone : ∀ x ∈ W, x ∉ W' → G.star D' x = ∅) :
    Remaining G D' (A ∩ D') W' S late d μ k n g := by
  have dec (x : V) : (G.star D' x).card ≤ (G.star D x).card :=
    card_le_card (filter_subset_filter _ sub)
  refine ⟨inter_subset_right, fun x y =>
    (card_le_card (inter_subset_inter sub (Subset.refl _))).trans (h.thin x y),
    fun x => (Nat.add_le_add_right (dec x) _).trans (h.degree x),?_,
    fun x hx off => (Nat.cast_le.mpr (dec x)).trans (h.spare x (sm hx) off),?_,?_⟩
  · intro x hx
    by_cases keep : x ∈ W
    · rw [gone x keep hx,card_empty,Nat.cast_zero]
      positivity
    exact (Nat.cast_le.mpr (dec x)).trans (h.tiny x keep)
  · intro x hx
    have le : G.star (A \ D') x ⊆ G.star (D \ D') x :=
      filter_subset_filter _ (sdiff_subset_sdiff h.marked (Subset.refl _))
    have num : ((G.star (A \ D') x).card:ℝ) ≤ (G.star (D \ D') x).card :=
      Nat.cast_le.mpr (card_le_card le)
    have pay := star_split G D D' x
    rw [inter_eq_right.mpr sub] at pay
    linarith only [num,pay,star_split G A D' x,h.compensation x (sm hx)]
  · intro Y hy few
    exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
      (inter_subset_inter (Subset.refl _) inter_subset_left))) (by norm_num : (0:ℝ) ≤ 2))
      (h.gap Y (hy.trans sm) few)

end
end MultiTotal.Residual

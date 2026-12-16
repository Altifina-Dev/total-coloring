import MultiTotalNext.ProtectCharges
import MultiTotalNext.FirstLinks

/-!
# Boundary test means in Lemma 7.6

Outside the selected cores, an edge can be charged only by the core
at its far endpoint. At a vertex in a selected core the second charge
also comes from an edge crossing that core's boundary. All counts in
these estimates refer to the original edge names.
-/

namespace MultiTotal.Protect

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] {G : Graph V E} {S : I → Finset V}
    {d : ℕ} {x : V} {P : Finset V} {θ η : ℝ}

theorem boundary_outside (G : Graph V E) (hx : x ∉ P) :
    G.edgeTo P x = ((G.star (G.boundary P) x).card : ℝ) := by
  rw [G.edgeTo_star]
  apply congrArg (fun M : Finset E => (M.card : ℝ))
  ext e
  simp only [mem_filter, G.mem_star, Graph.boundary, mem_univ, true_and]
  unfold Graph.other
  split <;> grind [Graph.Inc]

private theorem disjoint_incoming (G : Graph V E) {Q : Finset V}
    (dis : Disjoint P Q) (hx : x ∈ P) :
    G.edgeTo Q x ≤ (G.star (G.boundary P) x).card := by
  rw [G.edgeTo_star]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e he
  obtain ⟨inc, near⟩ := mem_filter.mp he
  have far := disjoint_right.mp dis near
  obtain ⟨_, hit⟩ := G.mem_star.mp inc
  refine G.mem_star.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hit⟩
  unfold Graph.other at far
  split at far <;> grind [Graph.Inc]

theorem sum_boundary (G : Graph V E) (P : Finset V) :
    ∑ x ∈ P, (G.star (G.boundary P) x).card = (G.boundary P).card := by
  rw [G.sum_inc]
  calc
    _ = ∑ _e ∈ G.boundary P, 1 := by
      refine sum_congr rfl fun e he => ?_
      have diff : ¬ (G.a e ∈ P ↔ G.b e ∈ P) := (mem_filter.mp he).2
      split <;> split <;> grind
    _ = _ := by simp

variable (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j))

include sep in
private theorem fees_away (G : Graph V E) (U : Finset I) (hx : ∀ i ∈ U, x ∉ S i) :
    ((∑ i ∈ U, (G.star (G.boundary (S i)) x).card : ℕ) : ℝ) =
      G.edgeTo (U.biUnion S) x := by
  have pair : (U : Set I).PairwiseDisjoint S := fun i _ j _ ne => sep i j ne
  rw [Nat.cast_sum, Graph.edgeTo, sum_biUnion pair]
  exact sum_congr rfl fun i hi => (boundary_outside G (hx i hi)).symm

variable [Fintype I]

include sep

theorem fees_outside_eq (G : Graph V E) (hx : ∀ i, x ∉ S i) :
    (fees G (fun i => G.boundary (S i)) x : ℝ) = G.edgeTo (univ.biUnion S) x :=
  fees_away sep G univ (fun i _ => hx i)

theorem fees_outside (reg : ∀ v, G.deg v = d) (hx : ∀ i, x ∉ S i) :
    fees G (fun i => G.boundary (S i)) x ≤ d := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [fees_outside_eq sep G hx, ← reg x]
  exact G.edgeTo_le_deg _ _

theorem fees_low (hx : ∀ i, x ∉ S i) (few : G.edgeTo (univ.biUnion S) x ≤ θ * d) :
    (fees G (fun i => G.boundary (S i)) x : ℝ) ≤ θ * d := by
  rwa [fees_outside_eq sep G hx]

theorem fees_inside (G : Graph V E) {i : I} (hx : x ∈ S i) :
    fees G (fun j => G.boundary (S j)) x ≤ 2 * (G.star (G.boundary (S i)) x).card := by
  have away (j : I) (hj : j ∈ univ.erase i) : x ∉ S j :=
    disjoint_left.mp (sep i j (mem_erase.mp hj).1.symm) hx
  have dis : Disjoint (S i) ((univ.erase i).biUnion S) := by
    refine disjoint_left.mpr fun y hy hu => ?_
    obtain ⟨j, hj, hjy⟩ := mem_biUnion.mp hu
    exact disjoint_left.mp (sep i j (mem_erase.mp hj).1.symm) hy hjy
  have cap := (fees_away sep G (univ.erase i) away).le.trans (disjoint_incoming G dis hx)
  rw [fees, ← sum_erase_add _ _ (mem_univ i), two_mul]
  exact Nat.add_le_add (Nat.cast_le.mp cap) le_rfl

theorem fees_le (reg : ∀ v, G.deg v = d) (x : V) :
    fees G (fun i => G.boundary (S i)) x ≤ 2 * d := by
  by_cases outside : ∀ i, x ∉ S i
  · exact (fees_outside sep reg outside).trans (by omega)
  push Not at outside
  obtain ⟨i, hi⟩ := outside
  apply (fees_inside sep G hi).trans
  apply Nat.mul_le_mul_left
  rw [← reg x]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

theorem fees_at_part (G : Graph V E) (compatible : ∀ i, P = S i ∨ Disjoint P (S i))
    (hx : x ∈ P) :
    fees G (fun i => G.boundary (S i)) x ≤ 2 * (G.star (G.boundary P) x).card := by
  by_cases hit : ∃ i, P = S i
  · obtain ⟨i, rfl⟩ := hit
    exact fees_inside sep G hx
  have dis (i : I) := (compatible i).resolve_left (fun eq => hit ⟨i, eq⟩)
  have none (i : I) : x ∉ S i := disjoint_left.mp (dis i) hx
  have all : Disjoint P (univ.biUnion S) := by
    refine disjoint_left.mpr fun y hy hu => ?_
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hu
    exact disjoint_left.mp (dis i) hy hi
  have bound := (fees_outside_eq sep G none).le.trans (disjoint_incoming G all hx)
  exact (Nat.cast_le.mp bound).trans (by omega)

theorem fees_part (G : Graph V E) (compatible : ∀ i, P = S i ∨ Disjoint P (S i)) :
    ∑ x ∈ P, fees G (fun i => G.boundary (S i)) x ≤ 2 * (G.boundary P).card := by
  rw [← sum_boundary G P, mul_sum]
  exact sum_le_sum fun _ hx => fees_at_part sep G compatible hx

theorem fees_weighted (reg : ∀ v, G.deg v = d) (dp : 0 < d)
    (H : Finset V) (out : ∀ v ∈ H, ∀ i, v ∉ S i) (i : I)
    (budget : ((G.boundary (S i)).card : ℝ) ≤ η * d ^ 2) :
    (3 / (d : ℝ)) * (∑ v ∈ H, G.edgeTo (S i) v / d *
      fees G (fun j => G.boundary (S j)) v) ≤ 3 * η * d := by
  have pos : (0 : ℝ) < d := by positivity
  have piece (v : V) (hv : v ∈ H) : G.edgeTo (S i) v / d *
      fees G (fun j => G.boundary (S j)) v ≤ (G.star (G.boundary (S i)) v).card := by
    rw [boundary_outside G (out v hv i)]
    apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (fees_outside sep reg (out v hv)))
      (by positivity))
    exact (div_mul_cancel₀ _ pos.ne').le
  have sum : ∑ v ∈ H, ((G.star (G.boundary (S i)) v).card : ℝ) ≤ (G.boundary (S i)).card := by
    rw [← Nat.cast_sum]
    apply Nat.cast_le.mpr
    rw [G.sum_inc]
    calc
      _ ≤ ∑ _e ∈ G.boundary (S i), 1 := by
        refine sum_le_sum fun e he => ?_
        have diff : ¬ (G.a e ∈ S i ↔ G.b e ∈ S i) := (mem_filter.mp he).2
        by_cases ha : G.a e ∈ H
        · have hb : G.b e ∉ H := fun h => diff (iff_of_false (out _ ha i) (out _ h i))
          simp [ha, hb]
        · simp only [ite_eq_right ha, zero_add]
          split <;> decide
      _ = _ := by simp
  have total := (sum_le_sum piece).trans (sum.trans budget)
  apply le_trans (mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ 3 / (d : ℝ)))
  rw [div_mul_eq_mul_div, div_le_iff₀ pos]
  exact le_of_eq (by ring)

end
end MultiTotal.Protect

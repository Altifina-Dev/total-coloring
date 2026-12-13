import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Expanding tests by one step in a graph of maximum degree two. -/

namespace TotalColoring.Round

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X]

def near (G : SimpleGraph X) (T : Finset X) :=
  univ.filter fun x => x ∈ T ∨ ∃ y ∈ T, G.Adj x y

theorem mem_near {G : SimpleGraph X} {T : Finset X} {x : X} :
    x ∈ near G T ↔ x ∈ T ∨ ∃ y ∈ T, G.Adj x y := by
  simp [near]

variable [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]

private theorem three (low : ∀ x, G.degree x ≤ 2) (x : X) :
    (insert x (G.neighborFinset x)).card ≤ 3 := by
  refine (card_insert_le _ _).trans ?_
  rw [card_neighborFinset_eq_degree]
  exact Nat.succ_le_succ (low x)

theorem near_small (low : ∀ x, G.degree x ≤ 2) (T : Finset X) :
    (near G T).card ≤ 3 * T.card := by
  let row (y : X) := insert y (G.neighborFinset y)
  have sub : near G T ⊆ T.biUnion row := by
    intro x hx
    rcases mem_near.mp hx with h | ⟨y, hy, adj⟩
    · exact mem_biUnion.mpr ⟨x, h, mem_insert_self _ _⟩
    · exact mem_biUnion.mpr ⟨y, hy, mem_insert_of_mem ((G.mem_neighborFinset y x).mpr adj.symm)⟩
  calc
    _ ≤ (T.biUnion row).card := card_le_card sub
    _ ≤ ∑ y ∈ T, (row y).card := card_biUnion_le
    _ ≤ ∑ _y ∈ T, 3 := sum_le_sum fun y _ => three G low y
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

theorem near_few (low : ∀ x, G.degree x ≤ 2) (A : Finset (Finset X)) {n : ℕ}
    (few : ∀ x, (A.filter fun T => x ∈ T).card ≤ n) (x : X) :
    ((A.image (near G)).filter fun T => x ∈ T).card ≤ 3 * n := by
  let row := insert x (G.neighborFinset x)
  let tests (y : X) := (A.filter fun T => y ∈ T).image (near G)
  have sub : ((A.image (near G)).filter fun T => x ∈ T) ⊆ row.biUnion tests := by
    intro S h
    obtain ⟨im, hx⟩ := mem_filter.mp h
    obtain ⟨T, ht, rfl⟩ := mem_image.mp im
    have witness : ∃ y ∈ row, y ∈ T := by
      rcases mem_near.mp hx with hit | ⟨y, hy, adj⟩
      · exact ⟨x, mem_insert_self _ _, hit⟩
      · exact ⟨y, mem_insert_of_mem ((G.mem_neighborFinset x y).mpr adj), hy⟩
    obtain ⟨y, hy, hyT⟩ := witness
    exact mem_biUnion.mpr ⟨y, hy, mem_image_of_mem _ (mem_filter.mpr ⟨ht, hyT⟩)⟩
  calc
    _ ≤ (row.biUnion tests).card := card_le_card sub
    _ ≤ ∑ y ∈ row, (tests y).card := card_biUnion_le
    _ ≤ ∑ _y ∈ row, n := sum_le_sum fun y _ => card_image_le.trans (few y)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (three G low x)

theorem near_loss (low : ∀ x, G.degree x ≤ 2) (U T : Finset X) :
    (T ∩ near G U).card ≤ 3 * (near G T ∩ U).card := by
  refine (card_le_card ?_).trans (near_small G low (near G T ∩ U))
  intro x hx
  obtain ⟨ht, hu⟩ := mem_inter.mp hx
  rcases mem_near.mp hu with hit | ⟨y, hy, adj⟩
  · exact mem_near.mpr (.inl (mem_inter.mpr ⟨mem_near.mpr (.inl ht), hit⟩))
  · have nearT : y ∈ near G T := mem_near.mpr (.inr ⟨x, ht, adj.symm⟩)
    exact mem_near.mpr (.inr ⟨y, mem_inter.mpr ⟨nearT, hy⟩, adj⟩)

end
end TotalColoring.Round

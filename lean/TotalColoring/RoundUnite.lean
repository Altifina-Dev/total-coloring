import TotalColoring.RoundLayers

/-! Summing over an edge partition recovers degrees and internal
edge counts. For a family of matchings the complementary count
at a vertex is the number of matchings that miss it. -/

namespace TotalColoring.Round

open Finset SimpleGraph
open scoped Classical

variable {C V : Type} [Fintype C]

section Partition

variable (G : SimpleGraph V) [DecidableRel G.Adj] (F : C → SimpleGraph V)
    (cov : ∀ x y, G.Adj x y ↔ ∃ i, (F i).Adj x y)
    (sep : Pairwise fun i j => Disjoint (F i) (F j))
include cov sep

private theorem row_union (S : Finset V) (x : V) :
    Extraction.degreeTo G S x = ∑ i, Extraction.degreeTo (F i) S x := by
  let row (i : C) := S.filter ((F i).Adj x)
  have dis : (↑(univ : Finset C) : Set C).PairwiseDisjoint row := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun y hi hj =>
      SimpleGraph.disjoint_left.mp (sep ne) x y (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have eq : S.filter (G.Adj x) = univ.biUnion row := by
    ext y
    constructor
    · intro hy
      obtain ⟨hs, edge⟩ := mem_filter.mp hy
      obtain ⟨i, hi⟩ := (cov x y).mp edge
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hs, hi⟩⟩
    · intro hy
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hy
      obtain ⟨hs, edge⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hs, (cov x y).mpr ⟨i, edge⟩⟩
  unfold Extraction.degreeTo
  rw [eq, card_biUnion dis, Nat.cast_sum]

theorem edges_union (S : Finset V) :
    Split.edges G S = ∑ i, Split.edges (F i) S := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [Finset.mul_sum]
  simp only [Split.edges, ← Extraction.sum_degreeTo_self, row_union G F cov sep S]
  rw [sum_comm]

theorem degree_union [Fintype V] (x : V) :
    G.degree x = ∑ i, (F i).degree x := by
  have ambient (H : SimpleGraph V) [DecidableRel H.Adj] :
      Extraction.degreeTo H univ x = (H.degree x : ℝ) := by
    have eq : univ.filter (H.Adj x) = H.neighborFinset x := by ext y; simp
    rw [Extraction.degreeTo, eq, card_neighborFinset_eq_degree]
  have sum := row_union G F cov sep univ x
  simp only [ambient] at sum
  exact_mod_cast sum

end Partition

theorem matched_degree [Fintype V] (J : C → SimpleGraph V) (thin : ∀ c, Thin (J c)) (x : V) :
    (∑ i, ((J i).degree x : ℝ)) + (∑ i, losses (J i) {x}) = Fintype.card C := by
  have part (i : C) : ((J i).degree x : ℝ) + losses (J i) {x} = 1 := by
    rw [← card_neighborFinset_eq_degree, losses, ← sum_boole, sum_singleton]
    by_cases h : free (J i) x
    · have eq : (J i).neighborFinset x = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        exact h y ((J i).mem_neighborFinset x y |>.mp hy)
      simp [eq, h]
    · obtain ⟨y, adj⟩ := not_forall.mp h
      have hy := not_not.mp adj
      have eq : (J i).neighborFinset x = {y} := by
        ext z
        rw [mem_neighborFinset, mem_singleton]
        exact ⟨fun hz => thin i x z y hz hy, fun e => e.symm ▸ hy⟩
      simp [eq, h]
  rw [← sum_add_distrib]
  simp only [part, sum_const, card_univ, nsmul_eq_mul, mul_one]

end TotalColoring.Round

import TotalColoring.BalanceTests

/-! The tests for transfers include the full neighborhood of each
host vertex, every padded block and every original paired core. -/

namespace TotalColoring.Host.Parts

open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} {d : ℕ} (R : P.Rows G L d)
    [DecidableEq (P.Vertex G L d)]

def visitSets : Finset (Finset (P.Vertex G L d)) :=
  (univ.image (fun y => (P.host G R).neighborFinset y) ∪
    univ.image (fun i => univ.map (P.embed G L d i))) ∪ P.pairedCores G L d

theorem visit_neighbor (y : P.Vertex G L d) :
    (P.host G R).neighborFinset y ∈ P.visitSets G R :=
  mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image_of_mem _ (mem_univ y)))))

theorem visit_block (i : I) : univ.map (P.embed G L d i) ∈ P.visitSets G R :=
  mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ i)))))

theorem visit_core (i : I) (paired : P.opposite i ≠ i) :
    P.originalCore G L d i ∈ P.visitSets G R :=
  mem_union.mpr (.inr (P.originalCore_mem G L d i paired))

theorem visit_few (reg : (P.host G R).IsRegularOfDegree d) (x : P.Vertex G L d) :
    ((P.visitSets G R).filter fun Y => x ∈ Y).card ≤ d+2 := by
  rw [visitSets, filter_union, filter_union]
  change _ ≤ (d+1)+1
  refine (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
  · let row (y) := (P.host G R).neighborFinset y
    have sub : ((univ.image row).filter fun Y => x ∈ Y) ⊆ (row x).image row := by
      intro Y hY
      obtain ⟨mem, hit⟩ := mem_filter.mp hY
      obtain ⟨y, _, rfl⟩ := mem_image.mp mem
      have adj := ((P.host G R).mem_neighborFinset y x).mp hit
      exact mem_image.mpr ⟨y, ((P.host G R).mem_neighborFinset x y).mpr adj.symm, rfl⟩
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [SimpleGraph.card_neighborFinset_eq_degree, reg x]
  · apply card_le_one.mpr
    intro Y hy Z hz
    obtain ⟨a, ax⟩ := mem_filter.mp hy
    obtain ⟨b, bx⟩ := mem_filter.mp hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp a
    obtain ⟨j, _, rfl⟩ := mem_image.mp b
    obtain ⟨u, _, rfl⟩ := mem_map.mp ax
    obtain ⟨v, _, eq⟩ := mem_map.mp bx
    rw [P.separate G L d _ _ _ _ eq]
  · apply card_le_one.mpr
    intro Y hy Z hz
    obtain ⟨a, ax⟩ := mem_filter.mp hy
    obtain ⟨b, bx⟩ := mem_filter.mp hz
    exact by_contra fun ne => disjoint_left.mp ((P.grouping G L d).cores Y a Z b ne) ax bx

end
end TotalColoring.Host.Parts

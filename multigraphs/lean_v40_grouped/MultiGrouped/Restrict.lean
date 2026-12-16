import MultiTotalNext.PadBuild

/-!
Restrict the family to the parts which receive padding. Closure under
the opposite map keeps each retained class intact. Omitting other
classes adds their names to the kept edges, but leaves the stars
unchanged away from the omitted parts.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical

variable {V E I : Type} (G : Graph V E) (P : Parts I V) (K : Finset I)
  (opp : ∀ i ∈ K, P.opposite i ∈ K)

def subParts : Parts ↥K V where
  part i := P.part i.val
  opposite i := ⟨P.opposite i.val,opp i.val i.property⟩
  inv i := Subtype.ext (P.inv i.val)
  disjoint i j ne := P.disjoint i.val j.val fun eq => ne (Subtype.ext eq)

@[simp] theorem subParts_part (i : ↥K) :
    (subParts P K opp).part i = P.part i.val := rfl

@[simp] theorem subParts_opposite (i : ↥K) :
    ((subParts P K opp).opposite i).val = P.opposite i.val := rfl

variable [Fintype E]

@[simp] theorem retainedPart_subParts (i : ↥K) :
    G.retainedPart (subParts P K opp) i = G.retainedPart P i.val := rfl

private theorem kept_iff {e : E} : e ∈ G.keptEdges P ↔ ∀ i, e ∉ G.retainedPart P i := by
  simp only [keptEdges,mem_filter,mem_univ,true_and]

theorem keptEdges_subParts :
    G.keptEdges P ⊆ G.keptEdges (subParts P K opp) := by
  intro e he
  exact (G.kept_iff _).mpr fun i => (G.kept_iff P).mp he i.val

theorem star_subParts (x : V) (outside : ∀ i, i ∉ K → x ∉ P.part i) :
    G.star (G.keptEdges P) x = G.star (G.keptEdges (subParts P K opp)) x := by
  refine Subset.antisymm (filter_subset_filter _ (G.keptEdges_subParts P K opp)) ?_
  intro e he
  obtain ⟨mem,inc⟩ := G.mem_star.mp he
  refine G.mem_star.mpr ⟨(G.kept_iff P).mpr ?_,inc⟩
  intro i hi
  by_cases hit : i ∈ K
  · exact (G.kept_iff (subParts P K opp)).mp mem ⟨i,hit⟩ hi
  have off : P.opposite i ∉ K := fun h => hit (P.inv i ▸ opp (P.opposite i) h)
  exact (G.retained_at P inc hi).elim (outside i hit) (outside (P.opposite i) off)

theorem partLoad_subParts (i : ↥K) :
    G.partLoad (subParts P K opp) i = G.partLoad P i.val := by
  unfold partLoad
  rw [subParts_part]
  refine sum_congr rfl fun x hx => congrArg card (G.star_subParts P K opp x ?_).symm
  intro j hj mem
  exact hj ((P.unique hx mem) ▸ i.property)

theorem padBounds_subParts {N d : ℕ} (bounds : G.PadBounds P N d) :
    G.PadBounds (subParts P K opp) N d :=
  ⟨fun i => bounds.size i.val,fun i => bounds.degree i.val⟩

end MultiTotal.Graph

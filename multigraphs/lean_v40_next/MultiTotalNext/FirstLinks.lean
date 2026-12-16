import MultiTotalNext.First

/-! Edges from a vertex into an arbitrary set, with multiplicity.
The same expression counts retained degrees of ordinary and bipartite cores. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E)
    {S T : Finset V} {d t : ℕ}

def across (S T : Finset V) : Finset E :=
  univ.filter fun e => (G.a e ∈ S ∧ G.b e ∈ T) ∨ (G.a e ∈ T ∧ G.b e ∈ S)

def edgeTo (S : Finset V) (x : V) : ℝ := ∑ y ∈ S, ((G.bundle x y).card : ℝ)

theorem across_comm (S T : Finset V) : G.across S T = G.across T S := by
  ext e
  simp [across, or_comm]

theorem across_self (S : Finset V) : G.across S S = G.inside S := by
  ext e
  simp [across, inside]

theorem edgeTo_star (S : Finset V) (x : V) :
    G.edgeTo S x = (((G.star univ x).filter (fun e => G.other x e ∈ S)).card : ℝ) := by
  let L := (G.star univ x).filter (fun e => G.other x e ∈ S)
  have f : (L : Set E).MapsTo (G.other x) S := fun _ h => (mem_filter.mp h).2
  have eq (y : V) (hy : y ∈ S) : L.filter (fun e => G.other x e = y) = G.bundle x y := by
    ext e
    simp only [L, mem_filter, mem_star, mem_univ, true_and, bundle]
    have ne := G.ne e
    unfold other
    split <;> grind [Inc]
  change G.edgeTo S x = (L.card : ℝ)
  rw [edgeTo, ← Nat.cast_sum, card_eq_sum_card_fiberwise f]
  exact congrArg Nat.cast (sum_congr rfl fun y hy => congrArg card (eq y hy).symm)

theorem edgeTo_across (sep : S = T ∨ Disjoint S T) {x : V} (hx : x ∈ S) :
    G.edgeTo T x = ((G.star (G.across S T) x).card : ℝ) := by
  rw [G.edgeTo_star]
  suffices (G.star univ x).filter (fun e => G.other x e ∈ T) = G.star (G.across S T) x by
    rw [this]
  ext e
  have alt : S = T ∨ x ∉ T := sep.imp_right (fun h => disjoint_left.mp h hx)
  simp only [mem_filter, mem_star, mem_univ, true_and, across]
  unfold other
  split <;> grind [Inc]

theorem edgeTo_inside {x : V} (hx : x ∈ S) :
    G.edgeTo S x = ((G.star (G.inside S) x).card : ℝ) := by
  rw [G.edgeTo_across (.inl rfl) hx, G.across_self]

theorem sum_edgeTo_comm (S T : Finset V) :
    ∑ x ∈ S, G.edgeTo T x = ∑ y ∈ T, G.edgeTo S y := by
  unfold edgeTo
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  have eq : G.bundle x y = G.bundle y x := by
    ext e
    simp only [bundle, mem_filter]
    grind
  rw [eq]

theorem edgeTo_mono (sub : S ⊆ T) (x : V) : G.edgeTo S x ≤ G.edgeTo T x :=
  sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.cast_nonneg _

theorem edgeTo_union (dis : Disjoint S T) (x : V) :
    G.edgeTo (S ∪ T) x = G.edgeTo S x + G.edgeTo T x := sum_union dis

theorem edgeTo_le_deg (S : Finset V) (x : V) : G.edgeTo S x ≤ G.deg x := by
  rw [G.edgeTo_star]
  exact Nat.cast_le.mpr (card_filter_le _ _)

variable [DecidableRel G.underlying.Adj]

theorem degreeTo_le_edges (S : Finset V) (x : V) :
    degreeTo G.underlying S x ≤ G.edgeTo S x := by
  have row : degreeTo G.underlying S x = ∑ _y ∈ S.filter (G.underlying.Adj x), (1 : ℝ) := by
    simp [degreeTo]
  rw [row, sum_filter]
  refine sum_le_sum fun y _ => ?_
  split
  · next h =>
      obtain ⟨ne, e, a, b⟩ := h
      rw [Nat.one_le_cast]
      exact card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, ne, a, b⟩⟩
  · exact Nat.cast_nonneg _

variable [Fintype V]

omit [DecidableRel G.underlying.Adj] in
theorem edgeTo_partition (hG : G.delta ≤ d) (dis : Disjoint S T) (x : V) :
    G.edgeTo S x + G.edgeTo T x ≤ d := by
  rw [← G.edgeTo_union dis]
  exact (G.edgeTo_le_deg _ x).trans (Nat.cast_le.mpr ((G.deg_le x).trans hG))

theorem edgeTo_le_multiple (hm : G.mu ≤ t) (S : Finset V) (x : V) :
    G.edgeTo S x ≤ t * degreeTo G.underlying S x := by
  have row : (t : ℝ) * degreeTo G.underlying S x =
      ∑ _y ∈ S.filter (G.underlying.Adj x), (t : ℝ) := by
    simp [degreeTo, mul_comm]
  rw [row, sum_filter]
  refine sum_le_sum fun y _ => ?_
  split
  · exact Nat.cast_le.mpr ((G.bundle_le x y).trans hm)
  · next absent =>
      have empty : G.bundle x y = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        obtain ⟨_, ne, a, b⟩ := mem_filter.mp he
        exact absent ⟨ne, e, a, b⟩
      simp [empty]

end
end MultiTotal.Graph

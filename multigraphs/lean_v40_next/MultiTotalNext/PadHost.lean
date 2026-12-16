import MultiTotalNext.Pad
import MultiTotalNext.PadUnion

/-!
## Lemma 6.5. The host gap

Work on the common vertex type after insertion of all the new vertices.
The base graph has the exterior and boundary copies and the auxiliary
matching. Each block contains a disjoint long and short side. Vertices
outside all blocks are the exterior.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I : Type} {X Z : I → Type}
    (G : Graph V E) (A : ∀ i, (X i ⊕ Z i) ↪ V)
    (J : ∀ i, SimpleGraph (X i ⊕ Z i))

abbrev padded := G.overlay (simpleNames (TotalColoring.Host.join A J))

variable [Fintype V] [Fintype E] [∀ i, Fintype (X i)] [∀ i, Fintype (Z i)]
    {N d : ℕ} {β : ℝ} {h : ∀ i, X i → ℕ}

theorem padded_deg (sep : Separate A) (pads : ∀ i, PadSpec N d (h i) (J i))
    (long : ∀ i x, G.deg (A i (.inl x)) = h i x)
    (short : ∀ i z, G.deg (A i (.inr z)) = 0)
    (outside : ∀ v, (∀ i x, A i x ≠ v) → G.deg v = d)
    (v : V) : (G.padded A J).deg v = d := by
  rw [padded, overlay_deg, simpleNames_deg]
  by_cases out : ∀ i x, A i x ≠ v
  · rw [join_degree_zero A J out, Nat.add_zero, outside v out]
  push Not at out
  obtain ⟨i, x, rfl⟩ := out
  rw [join_degree A J sep]
  cases x with
  | inl x =>
    rw [long, Nat.add_comm, ← simpleNames_deg]
    exact (pads i).long x
  | inr z =>
    rw [short, Nat.zero_add, ← simpleNames_deg]
    exact (pads i).short z

theorem padded_mu (hm : G.mu ≤ 2) (pads : ∀ i, PadSpec N d (h i) (J i))
    (short : ∀ i z, G.deg (A i (.inr z)) = 0) : (G.padded A J).mu ≤ 2 := by
  apply overlay_mu G _ hm ((simpleNames_mu _).trans (by decide))
  intro e
  apply eq_empty_of_forall_notMem
  intro f hf
  obtain ⟨_, _, ha, hb⟩ := mem_filter.mp hf
  have no (i : I) (z : Z i) (inc : G.Inc (A i (.inr z)) f) : False := by
    have pos : 0 < G.deg (A i (.inr z)) :=
      card_pos.mpr ⟨f, G.mem_star.mpr ⟨mem_univ _, inc⟩⟩
    rw [short] at pos
    exact (lt_irrefl _ pos)
  obtain ⟨i, x, y, a, b, adj⟩ := simpleNames_adj (TotalColoring.Host.join A J) e
  rw [← a] at ha
  rw [← b] at hb
  rcases x with x | z
  · rcases y with y | z
    · have cross := (pads i).bipartite.mem_of_adj adj
      simp at cross
    · exact no i z hb
  · exact no i z ha

variable [Fintype I]

omit [Fintype E] in
theorem padded_virtual (sep : Separate A) (pads : ∀ i, PadSpec N d (h i) (J i))
    (U : Finset V) (sm : U.card ≤ N * d) :
    2 * (((simpleNames (TotalColoring.Host.join A J)).inside U).card : ℝ) ≤
      1 / 20 * d * (inner A U).card := by
  rw [simpleNames_sum]
  apply join_bound A J sep U
  intro i
  rcases (pull A U i).eq_empty_or_nonempty with none | ne
  · simp [none]
  rw [← simpleNames_sum]
  exact ((pads i).sparse _ ne ((pull_card A U i).trans sm)).le

/-- Lemma 6.5. Each edge name of the base graph contributes independently. -/
theorem lemma_6_5 (hd : 1000 ≤ d) (hb : β ≤ 1 / 2)
    (sep : Separate A) (pads : ∀ i, PadSpec N d (h i) (J i))
    (cap : ∀ i x, (G.deg (A i x) : ℝ) ≤ d / 10000 + 1)
    (gap : ∀ T : Finset V, T.card ≤ N * d → (∀ v ∈ T, ∀ i x, A i x ≠ v) →
      2 * ((G.inside T).card : ℝ) ≤ (1 - β) * d * T.card)
    (U : Finset V) (sm : U.card ≤ N * d) :
    2 * (((G.padded A J).inside U).card : ℝ) ≤ (1 - β) * d * U.card := by
  refine G.overlay_gap _ hd hb (inner_subset A U) ?_ (padded_virtual A J sep pads U sm)
    (gap _ ((card_le_card sdiff_subset).trans sm) (fun _ hv => away A hv))
  intro v hv
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
  obtain ⟨x, _, rfl⟩ := mem_map.mp hi
  exact cap i x

end
end MultiTotal.Graph

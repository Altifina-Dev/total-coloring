import MultiTotal.Cover
import MultiTotal.Statements
import MultiTotal.Finish
import MultiTotal.ExtendStep

namespace MultiTotal

open Finset
open scoped Classical

namespace Graph

variable {V E : Type} [Fintype V] (G : Graph V E)

/-- Recolor an edge set with three additional colors while respecting a
single forbidden color at each vertex. The original coloring need only use A. -/
theorem extend {L : Finset E} {A B : Finset ℕ} {S : V → Finset ℕ}
    (hAB : Disjoint A B) (hB : B.card = 3) (hs : ∀ v, (S v).card ≤ 1)
    (c : E → ℕ) (hc : G.Proper L c) (hA : ∀ e ∈ L, c e ∈ A) :
    G.Paint L (A ∪ B) S :=
  G.extend_via G.cover G.finish hAB hB hs c hc hA

end Graph

/-- Theorem 1.5, including extension of each prescribed vertex coloring. -/
theorem theorem_1_5 : Theorem15 := by
  intro V E _ _ G k hk
  let A := range (k - 3)
  let B := range k \ A
  have sub : A ⊆ range k := range_subset_range.mpr (Nat.sub_le _ _)
  have size : B.card = 3 := by
    unfold B A
    rw [card_sdiff_of_subset sub, card_range, card_range]
    omega
  obtain ⟨c, hc, hr⟩ := G.edges_index
  have hA (e : E) (_ : e ∈ univ) : c e ∈ A :=
    mem_range.mpr (lt_of_lt_of_le (hr e) (by omega))
  have paint (S : V → Finset ℕ) (hs : ∀ v, (S v).card ≤ 1) :
      G.Paint univ (range k) S := by
    simpa only [B, union_sdiff_of_subset sub] using G.extend disjoint_sdiff size hs c hc hA
  refine ⟨fun S h => paint S (fun v => (h v).2), ?_⟩
  intro u _
  obtain ⟨d, hd, he⟩ := paint (fun v => {u v}) (by simp)
  refine ⟨d, hd, fun e => ⟨mem_range.mp (he e (mem_univ _)).1, ?_⟩⟩
  exact fun v hv eq => (he e (mem_univ _)).2 v hv (mem_singleton.mpr eq)

/-- Choosing a vertex coloring greedily gives the chromatic-index bound. -/
theorem Graph.index_plus_three {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) :
    G.chi ≤ G.index + 3 := by
  obtain ⟨u, hu⟩ := G.greedy (k := G.index + 3) (by have := G.delta_le_index; omega)
  obtain ⟨c, hc, hr⟩ := (theorem_1_5 G _ le_rfl).2 u hu
  exact Graph.Total.chi_le ⟨u, c, hu, hc, hr⟩

end MultiTotal

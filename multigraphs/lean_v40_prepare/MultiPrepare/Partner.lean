import MultiTotalNext.RoundOdd

/-!
For the second matching in the odd preparation, only the missed
vertices in D require partners. All missed vertices in X are excluded
as partners, including those outside D. Hall's row and column estimates
count distinct neighbors. The matching is then lifted to edge names.
-/

namespace MultiTotal.Prepare

open Finset TotalColoring.Extraction TotalColoring.EvenHost
open scoped Classical

variable {V E : Type} [DecidableEq V] {X D W : Finset V} {m : ℝ}

theorem partners (H : SimpleGraph V) [DecidableRel H.Adj] (sub : D ⊆ X)
    (pos : 0 < m) (few : ∀ v, degreeTo H X v ≤ m)
    (room : ∀ x ∈ D, 2*m ≤ degreeTo H W x) :
    ∃ f : ↥D ↪ V, ∀ x, f x ∈ W \ X ∧ H.Adj x.val (f x) := by
  let row : ↥D → Finset V := fun x => (W \ X).filter (H.Adj x.val)
  have lower (x : D) : m ≤ (row x).card := by
    have split : degreeTo H ((W \ X) ∪ X) x.val =
        degreeTo H (W \ X) x.val + degreeTo H X x.val := by
      have dis : Disjoint (W \ X) X := sdiff_disjoint
      unfold degreeTo
      rw [filter_union, card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _)),
        Nat.cast_add]
    have inc : W ⊆ (W \ X) ∪ X := by
      intro y hy
      by_cases hx : y ∈ X
      · exact mem_union_right _ hx
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hy,hx⟩)
    change m ≤ degreeTo H (W \ X) x.val
    linarith only [split, few x.val, (room x.val x.property).trans (degreeTo_mono H inc x.val)]
  have hall (T : Finset ↥D) : T.card ≤ (T.biUnion row).card := by
    let j : ↥D ↪ V := Function.Embedding.subtype _
    let S := T.map j
    let B := T.biUnion row
    have sx : S ⊆ X := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := mem_map.mp hx
      exact sub u.property
    have low (x : V) (hx : x ∈ S) : m ≤ degreeTo H B x := by
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      have inc : row u ⊆ B.filter (H.Adj (j u)) := by
        intro y hy
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨u,hu,hy⟩, (mem_filter.mp hy).2⟩
      exact (lower u).trans (Nat.cast_le.mpr (card_le_card inc))
    have high (y : V) (_ : y ∈ B) : degreeTo H S y ≤ m :=
      (degreeTo_mono H sx y).trans (few y)
    have count := (sum_le_sum low).trans ((sum_degreeTo_comm H S B).le.trans (sum_le_sum high))
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, show S.card = T.card from card_map j]
      at count
    exact_mod_cast le_of_mul_le_mul_right count pos
  obtain ⟨f, inj, ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  exact ⟨⟨f,inj⟩, fun x => mem_filter.mp (ok x)⟩

theorem second_matching [Fintype V] [Fintype E] (G : Graph V E) {M : Finset E}
    (sub : D ⊆ X) (miss : ∀ x ∈ X, G.star M x = ∅)
    (pos : 0 < m) (few : ∀ v, degreeTo (G.view univ) X v ≤ m)
    (room : ∀ x ∈ D, 2*m ≤ degreeTo (G.view univ) W x) :
    ∃ B Z, G.Matching B ∧ Disjoint M B ∧ Z ⊆ W \ X ∧
      (∀ x, (G.star B x).card = if x ∈ D ∪ Z then 1 else 0) ∧
      ∀ e ∈ B, (G.a e ∈ D ∧ G.b e ∈ Z) ∨ (G.b e ∈ D ∧ G.a e ∈ Z) := by
  obtain ⟨f, ok⟩ := partners (G.view univ) sub pos few room
  have rep : Representatives (G.view univ) D W f := by
    refine ⟨?_, fun x => (ok x).2⟩
    intro x
    obtain ⟨hw,hx⟩ := mem_sdiff.mp (ok x).1
    simp only [mem_sdiff]
    exact ⟨hw,fun h => hx (sub h)⟩
  have thin : TotalColoring.Round.Thin rep.second := by
    intro x y z hy hz
    have h : (rep.second.neighborFinset x).card ≤ 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, rep.second_degree]
      split <;> omega
    exact card_le_one.mp h _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hy)
      _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hz)
  obtain ⟨B, _, good, eq⟩ := G.lift_view rep.subgraph thin
  have ends (e : E) (he : e ∈ B) :
      (G.a e ∈ D ∧ G.b e ∈ targets f) ∨ (G.b e ∈ D ∧ G.a e ∈ targets f) := by
    have adj : (G.view B).Adj (G.a e) (G.b e) := ⟨e, he, .inl ⟨rfl,rfl⟩⟩
    rw [eq] at adj
    obtain ⟨x, hit⟩ := adj
    have tgt : f x ∈ targets f := mem_map.mpr ⟨x, mem_univ _, rfl⟩
    rcases hit with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
    · exact .inl ⟨x.property,tgt⟩
    · exact .inr ⟨x.property,tgt⟩
  refine ⟨B, targets f, good, ?_, ?_, ?_, ends⟩
  · refine disjoint_left.mpr fun e he hb => ?_
    have none (x : V) (hx : x ∈ D) (inc : G.Inc x e) : False := by
      have mem := G.mem_star.mpr ⟨he,inc⟩
      rw [miss x (sub hx)] at mem
      exact notMem_empty e mem
    rcases ends e hb with h | h
    · exact none _ h.1 (.inl rfl)
    · exact none _ h.1 (.inr rfl)
  · intro y hy
    obtain ⟨x, _, rfl⟩ := mem_map.mp hy
    exact (ok x).1
  · intro x
    rw [← Factor.missing_degree G good, eq, rep.second_degree]
    by_cases h : x ∈ D <;> by_cases z : x ∈ targets f <;> simp [h, z]

end MultiTotal.Prepare

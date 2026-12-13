import TotalColoring.RestoreExchange
import TotalColoring.RestorePair

/-! A simultaneous exchange loses at most one old neighbor per
vertex. The net increase and this possible loss bound the number
of new neighbors. -/

namespace TotalColoring.Restore.Blocks

open Finset SimpleGraph
open scoped Classical

variable {V K I : Type} {L Z : K → Finset V} {G F : SimpleGraph V}
    {x y u v : I → V}

private theorem helper_unique (distinct : ∀ i j, u i ≠ v j) (iu : Function.Injective u)
    (iv : Function.Injective v) {a b c : V} (ab : link u v a b) (ac : link u v a c) :
    b = c := by
  obtain ⟨i, hi⟩ := ab
  obtain ⟨j, hj⟩ := ac
  rcases hi with ⟨e, f⟩ | ⟨f, e⟩ <;> rcases hj with ⟨g, h⟩ | ⟨h, g⟩
  · obtain rfl := iu (e.trans g.symm)
    exact f.symm.trans h
  · exact (distinct i j (e.trans g.symm)).elim
  · exact (distinct j i (g.trans e.symm)).elim
  · obtain rfl := iv (e.trans g.symm)
    exact f.symm.trans h

private theorem placed {r s : I → V}
    (loc : ∀ i, ∃ k, r i ∈ L k ∧ s i ∈ Z k) (fresh : ∀ i, ¬ F.Adj (r i) (s i))
    {a b : V} (ab : link r s a b) :
    ¬ F.Adj a b ∧ ∃ k, (a ∈ L k ∧ b ∈ Z k) ∨ (b ∈ L k ∧ a ∈ Z k) := by
  refine ⟨ab.fresh fresh, ?_⟩
  obtain ⟨i, h⟩ := ab
  obtain ⟨k, hk⟩ := loc i
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨k, Or.inl hk⟩
  · exact ⟨k, Or.inr hk⟩

variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableRel G.Adj]

theorem exchange (sub : G ≤ F) {q : V → ℕ} {t : ℕ} (deg : ∀ z, G.degree z + q z = t)
    (distinct : ∀ i j, u i ≠ v j) (iu : Function.Injective u) (iv : Function.Injective v)
    (away : ∀ i j, u i ≠ x j ∧ u i ≠ y j ∧ v i ≠ x j ∧ v i ≠ y j)
    (old : ∀ i, G.Adj (u i) (v i))
    (fresh : ∀ i, ¬ F.Adj (x i) (v i) ∧ ¬ F.Adj (u i) (y i))
    (loc : ∀ i, ∃ k, x i ∈ L k ∧ y i ∈ Z k ∧ u i ∈ L k ∧ v i ∈ Z k)
    (cap : ∀ z, demand x z + demand y z ≤ q z) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      (∀ z, H.degree z + (q z - (demand x z + demand y z)) = t) ∧
      (∀ a b, H.Adj a b → G.Adj a b ∨ (¬ F.Adj a b ∧
        ∃ k, (a ∈ L k ∧ b ∈ Z k) ∨ (b ∈ L k ∧ a ∈ Z k))) ∧
      ∀ z, (H.neighborFinset z \ G.neighborFinset z).card ≤ q z + 1 := by
  let H := swapGraph G x y u v
  have grow (z : V) : H.degree z = G.degree z + demand x z + demand y z :=
    swap_degree G x y u v distinct iu iv away old (fun i =>
      ⟨fun h => (fresh i).1 (sub h), fun h => (fresh i).2 (sub h)⟩) z
  refine ⟨H, inferInstance, ?_, ?_, ?_⟩
  · intro z
    have := cap z
    rw [grow]
    specialize deg z
    omega
  · intro a b h
    rcases ((swap_adj G x y u v a b).mp h).2 with e | e | e
    · exact .inl e.1
    · refine Or.inr (placed ?_ (fun i => (fresh i).1) e)
      intro i
      obtain ⟨k, hx, _, _, hv⟩ := loc i
      exact ⟨k, hx, hv⟩
    · refine Or.inr (placed ?_ (fun i => (fresh i).2) e)
      intro i
      obtain ⟨k, _, hy, hu, _⟩ := loc i
      exact ⟨k, hu, hy⟩
  · intro z
    have lost (w : V) (hw : w ∈ G.neighborFinset z \ H.neighborFinset z) :
        link u v z w := by
      obtain ⟨adj, out⟩ := mem_sdiff.mp hw
      have e := (G.mem_neighborFinset z w).mp adj
      by_contra keep
      exact out ((H.mem_neighborFinset z w).mpr ⟨e.ne, Or.inl ⟨e, keep⟩⟩)
    have one : (G.neighborFinset z \ H.neighborFinset z).card ≤ 1 :=
      card_le_one.mpr fun b hb c hc => helper_unique distinct iu iv (lost b hb) (lost c hc)
    have o := card_sdiff_add_card_inter (G.neighborFinset z) (H.neighborFinset z)
    have n := card_sdiff_add_card_inter (H.neighborFinset z) (G.neighborFinset z)
    rw [card_neighborFinset_eq_degree] at o
    rw [card_neighborFinset_eq_degree, inter_comm, grow] at n
    specialize cap z
    omega

end TotalColoring.Restore.Blocks

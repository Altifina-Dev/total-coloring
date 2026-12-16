import MultiComparison.Trace
import MultiTotalNext.FirstProposition

/-! Outside the padding and the grouped cores every vertex has a
single original preimage. A named internal edge has both ends in
that preimage, and no such edge can be omitted from the trace. -/

namespace MultiTotal.Division.Frame.Trace

open Finset
open scoped Classical

variable {V E J C U B : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype U] {T : Frame P C} {H : Graph U B}
    {c : C} (Z : T.Trace H c)

theorem outer_card (S : Finset V) (sub : S ⊆ P.X \ T.pad)
    (same : ∀ x ∈ S, T.tag x = c) : (originalSet Z.vertex S).card = S.card := by
  have out : S ⊆ (P.X ∪ P.W) \ T.pad := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp (sub hx)
    exact mem_sdiff.mpr ⟨mem_union_left _ a,b⟩
  apply card_bij (fun u _ => Z.vertex u)
  · exact fun _ h => mem_originalSet.mp h
  · intro u hu v _ eq
    have mem := mem_originalSet.mp hu
    obtain ⟨_,_,unique⟩ := Z.exterior _ (out mem) (same _ mem)
    exact (unique u rfl).trans (unique v eq.symm).symm
  · intro x hx
    obtain ⟨u,eq,_⟩ := Z.exterior x (out hx) (same x hx)
    exact ⟨u,mem_originalSet.mpr (eq.symm ▸ hx),eq⟩

variable [Fintype E] [DecidableEq E] [Fintype B]

theorem outer_edges
    (cover : ∀ e ∈ T.A, G.a e ∈ P.X \ T.pad → G.b e ∈ P.X \ T.pad →
      T.tag (G.a e) = c → ∃ q, Z.name q = e)
    (S : Finset V) (sub : S ⊆ P.X \ T.pad) (same : ∀ x ∈ S, T.tag x = c) :
    (G.inside S ∩ T.A).card = (H.inside (originalSet Z.vertex S)).card := by
  have used (e : B) (he : e ∈ H.inside (originalSet Z.vertex S)) : e ∈ Z.used := by
    by_contra miss
    simp only [Graph.inside,mem_filter,mem_univ,true_and,mem_originalSet] at he
    obtain ⟨x,off⟩ := mem_sdiff.mp (sub he.1)
    exact (Z.omitted e miss).1 (mem_sdiff.mpr ⟨mem_union_left _ x,off⟩)
  have both (q : ↥Z.used) :
      q.val ∈ H.inside (originalSet Z.vertex S) ↔ Z.name q ∈ G.inside S := by
    simp only [Graph.inside,mem_filter,mem_univ,true_and,mem_originalSet]
    rcases (Z.keep q).2 with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b]
    · rw [a,b,and_comm]
  symm
  apply card_bij (fun e he => Z.name ⟨e,used e he⟩)
  · intro e he
    exact mem_inter.mpr ⟨(both ⟨e,used e he⟩).mp he,(Z.keep _).1⟩
  · intro e he f hf eq
    exact congrArg (fun q : ↥Z.used => q.val) (Z.name.injective eq)
  · intro e he
    obtain ⟨inside,ha⟩ := mem_inter.mp he
    have hit := inside
    simp only [Graph.inside,mem_filter,mem_univ,true_and] at hit
    obtain ⟨q,rfl⟩ := cover e ha (sub hit.1) (sub hit.2) (same _ hit.1)
    exact ⟨q.val,(both q).mpr inside,rfl⟩

theorem outer_gap [DecidableRel H.underlying.Adj] {n N m : ℕ} {α : ℕ → ℝ} {r a β γ : ℝ}
    (R : H.Extraction T.D n N m α r a β γ) (L : R.later.Tests)
    (outside : ∀ u, Z.vertex u ∈ (P.X ∪ P.W) \ T.pad →
      u ∈ (R.later.absorb L).exterior H T.D)
    (cover : ∀ e ∈ T.A, G.a e ∈ P.X \ T.pad → G.b e ∈ P.X \ T.pad →
      T.tag (G.a e) = c → ∃ q, Z.name q = e)
    (S : Finset V) (sub : S ⊆ P.X \ T.pad) (small : S.card ≤ N*T.D)
    (same : ∀ x ∈ S, T.tag x = c) :
    2*((G.inside S ∩ T.A).card:ℝ) ≤ (1-β)*T.D*S.card := by
  have live : originalSet Z.vertex S ⊆ (R.later.absorb L).exterior H T.D := by
    intro u hu
    obtain ⟨x,off⟩ := mem_sdiff.mp (sub (mem_originalSet.mp hu))
    exact outside u (mem_sdiff.mpr ⟨mem_union_left _ x,off⟩)
  have eq := Z.outer_card S sub same
  have gap := R.later.outside_gap L _ live (eq.le.trans small)
  rwa [← Z.outer_edges cover S sub same,eq] at gap

end MultiTotal.Division.Frame.Trace

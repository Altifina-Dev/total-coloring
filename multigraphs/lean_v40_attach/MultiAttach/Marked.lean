import MultiAttach.Transport
import MultiOdd.Away

/-! Count a distinguished set of old edge names after adding the
replacement groups. Edges avoiding a fixed group remain available
when their endpoints are moved and new internal edges are added. -/

namespace MultiTotal.Attach

open Finset
open scoped Classical
noncomputable section

variable {V W E F : Type} [Fintype E] (G : Graph V E)

section Overlay

variable [Fintype F] (H : Graph V F)

theorem overlay_marked (R : Finset E) (U : Finset V) :
    ((G.overlay H).inside U ∩ R.map Function.Embedding.inl).card =
      (G.inside U ∩ R).card := by
  have eq : (G.overlay H).inside U ∩ R.map Function.Embedding.inl =
      (G.inside U ∩ R).map Function.Embedding.inl := by
    ext e
    constructor
    · intro he
      obtain ⟨inside,hr⟩ := mem_inter.mp he
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hr
      exact mem_map.mpr ⟨a,mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp inside).2⟩,ha⟩,rfl⟩
    · intro he
      obtain ⟨a,ha,rfl⟩ := mem_map.mp he
      obtain ⟨inside,hr⟩ := mem_inter.mp ha
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp inside).2⟩,
        mem_map.mpr ⟨a,hr,rfl⟩⟩
  rw [eq,card_map]

omit [Fintype E] [Fintype F] in
theorem overlay_marked_star (R : Finset E) (x : V) :
    ((G.overlay H).star (R.map Function.Embedding.inl) x).card = (G.star R x).card := by
  unfold Graph.star
  rw [filter_map,card_map]
  rfl

theorem overlay_left_away (S : Finset V) (x : V) :
    (Odd.away G S x).card ≤ (Odd.away (G.overlay H) S x).card := by
  refine card_le_card_of_injOn Sum.inl ?_ (fun _ _ _ _ => Sum.inl.inj)
  intro e he
  simp only [mem_coe,Odd.away,Graph.mem_star,mem_filter,mem_univ,true_and] at he ⊢
  exact he

end Overlay

theorem push_away [Fintype V] (π : V → W) (ok : ∀ e, π (G.a e) ≠ π (G.b e))
    (S : Finset W) (x : V) :
    (Odd.away G (univ.filter fun v => π v ∈ S) x).card ≤
      (Odd.away (push G π ok) S (π x)).card := by
  apply card_le_card
  intro e he
  simp only [Odd.away,Graph.mem_star,mem_filter,mem_univ,true_and] at he ⊢
  exact ⟨he.1,push_inc G π ok he.2⟩

end
end MultiTotal.Attach

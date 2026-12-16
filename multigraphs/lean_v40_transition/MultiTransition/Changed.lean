import MultiSwitch.Result
import MultiFactors.Ground

/-! No virtual switch changes an incidence in a cell. At every
vertex count all changed names, including the artificial ones. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical
noncomputable section

open Switch

variable {V E I J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [Fintype E] [DecidableEq E] {T : Frame P C}
    {k q j : ℕ} {b η γ : ℝ} {A S K U W : Finset E}
    {Q : V → Finset E} {r : V → ℕ} {L Z : I → Finset V} {β : I → ℝ}

omit [Fintype V] [Fintype E] in
theorem differences (A D K U : Finset E) :
    A \ (((A \ D) \ K) ∪ U) ⊆ D ∪ K ∪ U ∧
    (((A \ D) \ K) ∪ U) \ A ⊆ D ∪ K ∪ U := by
  constructor <;> intro e he <;> simp only [mem_sdiff,mem_union] at he ⊢ <;> tauto

variable [DecidableEq V]
    (s : Switched G A W S (A ∩ (T.A ∩ T.virtual)) (P.X ∪ P.W) Q L Z β T.D q k γ K U r)

include s

theorem changed_point (x : V) :
    ((G.star (univ.biUnion Q ∪ K ∪ U) x).card:ℝ) + r x ≤ 22*err T.D+2 := by
  refine le_trans (add_le_add ?_ le_rfl) (s.cost x)
  rw [← Nat.cast_add,Nat.cast_le]
  unfold Graph.star
  rw [filter_union]
  exact card_union_le _ _

theorem changed_off (gr : T.Ground j b η) (stock : Stock G W S L Z)
    (left : ∀ i, L i ⊆ T.pad) (right : ∀ i, Z i ⊆ T.pad) (x : V) (out : x ∉ P.X) :
    G.star (univ.biUnion Q ∪ K ∪ U) x = G.star (univ.biUnion Q) x := by
  have ends (e : E) (he : e ∈ K ∨ e ∈ U) : G.a e ∈ T.pad ∧ G.b e ∈ T.pad := by
    rcases he with hk | hu
    · exact gr.ends e (mem_inter.mp (mem_inter.mp (s.removed hk)).2).2
    · have h : (G.view S).Adj (G.a e) (G.b e) := ⟨e,s.inserted hu,Or.inl ⟨rfl,rfl⟩⟩
      obtain ⟨i,hi⟩ := ((stock.all _ _).mp h).2
      rcases hi with ⟨a,b⟩ | ⟨a,b⟩
      · exact ⟨left i a,right i b⟩
      · exact ⟨right i b,left i a⟩
  ext e
  simp only [Graph.mem_star,mem_union]
  refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨Or.inl (Or.inl h.1),h.2⟩⟩
  by_contra miss
  obtain ⟨ha,hb⟩ := ends e (by have := h.1; tauto)
  exact out (gr.pad (h.2.elim (fun eq => eq ▸ ha) (fun eq => eq ▸ hb)))

end
end MultiTotal.Transition

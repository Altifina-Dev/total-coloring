import MultiMain.Helpers
import MultiTotal.Simple

/-! Select fresh virtual names for a simple graph on the available
pairs. The map to the other endpoint identifies the selected star
with the neighbor set. Removing the selected names removes precisely
the selected pairs from the available support. -/

namespace MultiTotal.Switch

open Finset Graph SimpleGraph
open scoped Classical

variable {V E : Type}

theorem slots_mono (G : Graph V E) {S T : Finset E}
    (simple : ∀ x, Set.InjOn (G.other x) ↑(G.star S x)) (sub : T ⊆ S) :
    ∀ x, Set.InjOn (G.other x) ↑(G.star T x) := by
  intro x
  apply (simple x).mono
  intro e he
  obtain ⟨ht,hx⟩ := G.mem_star.mp he
  exact G.mem_star.mpr ⟨sub ht,hx⟩

private theorem slot_degree [Fintype V] (G : Graph V E) (U : Finset E)
    (simple : ∀ x, Set.InjOn (G.other x) ↑(G.star U x)) (x : V) :
    (G.star U x).card = (Graph.simpleNames (G.view U)).deg x := by
  rw [simpleNames_deg,← card_neighborFinset_eq_degree]
  apply card_bij (fun e _ => G.other x e)
  · intro e he
    obtain ⟨hu,hx⟩ := G.mem_star.mp he
    apply (mem_neighborFinset _ _ _).mpr
    refine ⟨e,hu,?_⟩
    unfold Graph.other
    split
    · rename_i eq
      exact Or.inl ⟨eq,rfl⟩
    · rename_i ne
      exact Or.inr ⟨rfl,Or.resolve_left hx ne⟩
  · exact fun _ he _ hf eq => simple x he hf eq
  · intro y hy
    obtain ⟨e,he,h⟩ := (mem_neighborFinset _ _ _).mp hy
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨e,G.mem_star.mpr ⟨he,Or.inl rfl⟩,by simp [Graph.other]⟩
    · exact ⟨e,G.mem_star.mpr ⟨he,Or.inr rfl⟩,by simp [Graph.other,G.ne e]⟩

theorem realize [Fintype V] [DecidableEq E] (G : Graph V E) (S : Finset E)
    (H : SimpleGraph V) [da : DecidableRel H.Adj]
    (simple : ∀ x, Set.InjOn (G.other x) ↑(G.star S x)) (sub : H ≤ G.view S) :
    ∃ U ⊆ S, G.view U = H ∧ (∀ x, (G.star U x).card = (Graph.simpleNames H).deg x) ∧
      ∀ x y, (G.view (S \ U)).Adj x y ↔ (G.view S).Adj x y ∧ ¬H.Adj x y := by
  have eq : da = fun x y => Classical.propDecidable (H.Adj x y) := Subsingleton.elim _ _
  subst da
  let U := S.filter fun e => H.Adj (G.a e) (G.b e)
  have inside : U ⊆ S := filter_subset _ _
  have ends {e : E} {x y : V} (h : G.Joins e x y) :
      H.Adj (G.a e) (G.b e) ↔ H.Adj x y := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact ⟨fun a => a.symm,fun a => a.symm⟩
  have view : G.view U = H := by
    apply le_antisymm
    · rintro x y ⟨e,he,h⟩
      exact (ends h).mp (mem_filter.mp he).2
    · intro x y adj
      obtain ⟨e,he,h⟩ := sub adj
      exact ⟨e,mem_filter.mpr ⟨he,(ends h).mpr adj⟩,h⟩
  refine ⟨U,inside,view,?_,?_⟩
  · intro x
    have card := slot_degree G U (slots_mono G simple inside) x
    rw [view] at card
    exact card
  · intro x y
    constructor
    · rintro ⟨e,he,h⟩
      obtain ⟨hs,out⟩ := mem_sdiff.mp he
      exact ⟨⟨e,hs,h⟩,fun adj => out (mem_filter.mpr ⟨hs,(ends h).mpr adj⟩)⟩
    · rintro ⟨⟨e,he,h⟩,miss⟩
      exact ⟨e,mem_sdiff.mpr ⟨he,fun hu => miss ((ends h).mp (mem_filter.mp hu).2)⟩,h⟩

end MultiTotal.Switch

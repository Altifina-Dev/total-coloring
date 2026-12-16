import MultiCopies.Base
import MultiMain.Imbalance
import MultiTotal.Simple

/-! Copying the candidate names preserves their endpoints and the
incidence counts on each shore. The additional edges of the new
graph are outside the copied name sets. -/

namespace MultiTotal.Switch

open Finset Layers

variable {V E F I K : Type} {G : Graph V E} {D : Finset E}

private theorem other_copy (G : Graph V E) (H : Graph (K × V) F)
    (k : K) (x : V) (e : E) :
    (graph G H).other (k,x) (edge F k e) = (k,G.other x e) := by
  by_cases a : G.a e = x <;> simp [Graph.other,a]

variable [Fintype K]

theorem copy_cross (H : Graph (K × V) F) {L Z : I → Finset V}
    (cross : ∀ i, ∀ z ∈ Z i, ∀ e ∈ G.star D z, G.other z e ∈ L i) :
    ∀ ki : K × I, ∀ z ∈ (Z ki.2).map (put ki.1),
      ∀ e ∈ (graph G H).star (copies K F D) z,
        (graph G H).other z e ∈ (L ki.2).map (put ki.1) := by
  rintro ⟨k,i⟩ ⟨l,z⟩ hz
  obtain ⟨eq,hz'⟩ := (mem_map_put (Z i) k l z).mp hz
  subst l
  rw [star_copies]
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_map.mp he
  rw [other_copy,mem_map_put]
  exact ⟨rfl,cross i z hz' a ha⟩

theorem copy_simple (H : Graph (K × V) F) {Z : I → Finset V}
    (simple : ∀ i, ∀ z ∈ Z i, Set.InjOn (G.other z) ↑(G.star D z)) :
    ∀ ki : K × I, ∀ z ∈ (Z ki.2).map (put ki.1),
      Set.InjOn ((graph G H).other z) ↑((graph G H).star (copies K F D) z) := by
  rintro ⟨k,i⟩ ⟨l,z⟩ hz
  obtain ⟨eq,hz'⟩ := (mem_map_put (Z i) k l z).mp hz
  subst l
  rw [star_copies]
  intro e he f hf same
  obtain ⟨a,ha,rfl⟩ := mem_map.mp he
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hf
  rw [other_copy,other_copy] at same
  exact congrArg (edge F k) (simple i z hz' ha hb (congrArg Prod.snd same))

theorem copy_opposite (H : Graph (K × V) F) {B : Finset E} {L Z : Finset V}
    (h : Stage.Opposite G D B L Z) (k : K) :
    Stage.Opposite (graph G H) (copies K F D) (copies K F B)
      (L.map (put k)) (Z.map (put k)) := by
  rintro (⟨j,e⟩ | f) hd out
  · have hb : e ∉ B := fun he => out ((inl_mem_copies F B j e).mpr he)
    obtain ⟨left,right⟩ := h e ((inl_mem_copies F D j e).mp hd) hb
    simp only [graph_a_inl,graph_b_inl,mem_map_put]
    exact ⟨and_congr Iff.rfl left,and_congr Iff.rfl right⟩
  · exact (inr_notMem_copies K D f hd).elim

theorem copy_sum (G : Graph V E) (H : Graph (K × V) F) (D : Finset E)
    (A : Finset V) (k : K) :
    (∑ x ∈ A.map (put k), ((graph G H).star (copies K F D) x).card) =
      ∑ x ∈ A, (G.star D x).card := by
  simp only [sum_map,put_apply,star_copies,card_map]

theorem copy_volume [DecidableEq K] [DecidableEq V] (G : Graph V E)
    (H : Graph (K × V) F) (D : Finset E) (L Z : Finset V) (k : K) :
    (∑ x ∈ L.map (put k) ∪ Z.map (put k), ((graph G H).star (copies K F D) x).card) =
      ∑ x ∈ L ∪ Z, (G.star D x).card := by
  rw [← map_union,copy_sum]

end MultiTotal.Switch

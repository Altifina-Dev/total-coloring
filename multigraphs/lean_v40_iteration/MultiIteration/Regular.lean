import MultiCopies.PlanParts

/-! Regular tests are chosen after the reserve. Copy all of them,
including the prescribed external family, with their incidence bound. -/

namespace MultiTotal.Iteration

open Finset Division Division.Frame Layers TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I K F J : Type} {G : Graph V E} {p : ℕ} [DecidableEq V]

structure Regular (P : Plan G J p) (L Z : I → Finset V)
    (H : Finset (Finset V)) (d N a : ℕ) : Prop where
  sets : ∀ Y ∈ H, Y ⊆ P.X ∪ P.W ∧ Y.card ≤ 1001*(N*d)
  few : ∀ x, (H.filter fun Y => x ∈ Y).card ≤ d^a
  one : ∀ x ∈ P.X ∪ P.W, {x} ∈ H
  high : ∀ i, assigned P i ∈ H
  left : ∀ i, L i ∈ H
  right : ∀ i, Z i ∈ H

variable [Fintype K] [DecidableEq K] {P : Plan G J p} {L Z : I → Finset V}
    {H : Finset (Finset V)} {Y : Finset V} {d N a : ℕ}

def repeatTests (K : Type) [Fintype K] [DecidableEq K] (H : Finset (Finset V)) :=
  univ.biUnion fun k : K => H.image fun Y => Y.map (put k)

theorem repeat_mem (hit : Y ∈ H) (k : K) : Y.map (put k) ∈ repeatTests K H :=
  mem_biUnion.mpr ⟨k,mem_univ _,mem_image.mpr ⟨Y,hit,rfl⟩⟩

theorem repeat_few (H : Finset (Finset V)) (k : K) (x : V) :
    ((repeatTests K H).filter fun Y => (k,x) ∈ Y).card ≤ (H.filter fun Y => x ∈ Y).card := by
  refine le_trans (card_le_card ?_) (card_image_le (f := fun Y => Y.map (put k)))
  intro W hw
  obtain ⟨hit,hx⟩ := mem_filter.mp hw
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hit
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hi
  obtain ⟨eq,hx'⟩ := (mem_map_put Y i k x).mp hx
  exact mem_image.mpr ⟨Y,mem_filter.mpr ⟨hY,hx'⟩,by rw [eq]⟩

theorem Regular.copy (h : Regular P L Z H d N a) (M : Graph (K × V) F)
    (real : F → Prop) (lab : (K × V) → F → Fin p → Bool) :
    Regular (plan P M real lab) (fun ki : K × I => (L ki.2).map (put ki.1))
      (fun ki => (Z ki.2).map (put ki.1)) (repeatTests K H) d N a := by
  refine ⟨?_,fun ⟨k,x⟩ => (repeat_few H k x).trans (h.few x),?_,?_,
    fun ki => repeat_mem (h.left ki.2) ki.1,fun ki => repeat_mem (h.right ki.2) ki.1⟩
  · intro W hw
    obtain ⟨k,_,hit⟩ := mem_biUnion.mp hw
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hit
    obtain ⟨sub,cap⟩ := h.sets Y hY
    refine ⟨?_,by rw [card_map]; exact cap⟩
    rintro ⟨i,x⟩ hx
    simp only [mem_union,plan_X,plan_W]
    exact mem_union.mp (sub ((mem_map_put Y k i x).mp hx).2)
  · rintro ⟨k,x⟩ hx
    simp only [mem_union,plan_X,plan_W] at hx
    simpa only [map_singleton,put_apply] using repeat_mem (h.one x (mem_union.mpr hx)) k
  · rintro ⟨k,i⟩
    rw [plan_assigned]
    exact repeat_mem (h.high i) k

end
end MultiTotal.Iteration

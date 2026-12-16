import MultiOwner.Result
import TotalColoring.SlotsTightIncidence

/-! Count neighboring classes using the original edge names. -/

namespace MultiTotal.Owners

open Finset
open private count_hits from TotalColoring.SlotsTightIncidence
open scoped Classical
noncomputable section

variable {V E Y : Type} [Fintype Y] (G : Graph V E) (R : Finset E) (U : Y → Finset V)

def near (i : Y) : Finset Y :=
  univ.filter fun j => ∃ v ∈ U i, ∃ w ∈ U j, v ≠ w ∧ ∃ e ∈ R, G.Inc v e ∧ G.Inc w e

theorem near_symm (i j : Y) (adj : j ∈ near G R U i) : i ∈ near G R U j := by
  obtain ⟨v,hv,w,hw,ne,e,he,l,r⟩ := (mem_filter.mp adj).2
  exact mem_filter.mpr ⟨mem_univ _,w,hw,v,hv,ne.symm,e,he,r,l⟩

theorem near_le (apart : ∀ i j v, v ∈ U i → v ∈ U j → i = j) (i : Y) :
    ((near G R U i).card:ℝ) ≤ ∑ v ∈ U i, ((G.star R v).card:ℝ) := by
  rw [← Nat.cast_sum,Nat.cast_le]
  let out (v : V) := (G.star R v).image (G.other v)
  apply le_trans _ (sum_le_sum (s := U i) (fun v _ => show (out v).card ≤ _ from card_image_le))
  apply le_trans _ (card_biUnion_le (s := U i) (t := out))
  apply count_hits U apart
  intro j hj
  obtain ⟨v,hv,w,hw,ne,e,he,l,r⟩ := (mem_filter.mp hj).2
  refine ⟨w,hw,mem_biUnion.mpr ⟨v,hv,mem_image.mpr ⟨e,G.mem_star.mpr ⟨he,l⟩,?_⟩⟩⟩
  unfold Graph.other
  split <;> grind [Graph.Inc]

variable {I : Type} {X : I → Type} [Fintype I] [∀ i, Fintype (X i)]
    (F : (Σ i, X i) → Finset V)

theorem near_total (apart : ∀ i j v, v ∈ F i → v ∈ F j → i = j)
    (i : I) (S : Finset V) (inside : ∀ x : X i, F ⟨i,x⟩ ⊆ S) :
    (∑ x : X i, ((near G R F ⟨i,x⟩).card:ℝ)) ≤ (Group.incidences G R S:ℝ) := by
  have dis : ((univ : Finset (X i)) : Set (X i)).PairwiseDisjoint (fun x => F ⟨i,x⟩) := by
    intro x _ y _ ne
    exact disjoint_left.mpr fun v hx hy => ne (eq_of_heq (Sigma.mk.inj (apart _ _ v hx hy)).2)
  apply (sum_le_sum (s := univ) (fun x _ => near_le G R F apart ⟨i,x⟩)).trans
  rw [← sum_biUnion dis,Group.incidences,Nat.cast_sum]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
  intro v hv
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hv
  exact inside x hx

end
end MultiTotal.Owners

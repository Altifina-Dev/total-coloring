import MultiTotalNext.RoundTrace
import MultiTotalNext.PadNames
import TotalColoring.RestoreSimultaneous

/-! Helpers are distinct at both ends. Retain the chosen name of each
helper edge, even if the remaining graph contains parallel edges. -/

namespace MultiTotal.Stage

open Finset SimpleGraph TotalColoring.Restore Graph
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype I] [Fintype V] [DecidableEq V]
    {u v : I → V} (G : Graph V E) {T : Finset E}

omit [Fintype V] in
theorem take_helpers (distinct : ∀ i j, u i ≠ v j) (iu : Function.Injective u)
    (iv : Function.Injective v) (old : ∀ i, (G.view T).Adj (u i) (v i)) :
    ∃ K ⊆ T, G.Matching K ∧
      ∀ z, (G.star K z).card = demand u z + demand v z := by
  classical
  choose e he h using (show ∀ i, ∃ e ∈ T, G.Joins e (u i) (v i) from old)
  have inject : Function.Injective e := by
    intro i j eq
    have a := h i
    rw [eq] at a
    have b := h j
    apply iu
    unfold Joins at a b
    grind
  let K := univ.image e
  have count (z : V) : (G.star K z).card = demand u z + demand v z := by
    let A := univ.filter fun i => u i = z
    let B := univ.filter fun i => v i = z
    have eq : G.star K z = (A ∪ B).image e := by
      ext w
      simp only [mem_star,K,mem_image,mem_univ,true_and,A,B,mem_union,mem_filter]
      constructor
      · rintro ⟨⟨i,rfl⟩,inc⟩
        have hj := h i
        refine ⟨i,?_,rfl⟩
        unfold Joins at hj
        unfold Inc at inc
        grind
      · rintro ⟨i,hi,rfl⟩
        have hj := h i
        refine ⟨⟨i,rfl⟩,?_⟩
        unfold Joins at hj
        unfold Inc
        grind
    have dis : Disjoint A B := disjoint_left.mpr fun i a b =>
      distinct i i ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)
    rw [eq,card_image_of_injective _ inject,card_union_of_disjoint dis]
    rfl
  refine ⟨K,image_subset_iff.mpr (fun i _ => he i),?_,count⟩
  intro z
  rw [count]
  have atMost (f : I → V) (inj : Function.Injective f) : demand f z ≤ 1 :=
    card_le_one.mpr fun _ a _ b => inj ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)
  by_cases hit : ∃ i, u i = z
  · obtain ⟨i,rfl⟩ := hit
    have zero : demand v (u i) = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      fun j hj => distinct i j (mem_filter.mp hj).2.symm)
    rw [zero,add_zero]
    exact atMost u iu
  · have zero : demand u z = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      fun j hj => hit ⟨j,(mem_filter.mp hj).2⟩)
    rw [zero,zero_add]
    exact atMost v iv

theorem inserted_degree (x y u v : I → V) (distinct : ∀ i j, u i ≠ v j)
    (iu : Function.Injective u) (iv : Function.Injective v)
    (away : ∀ i j, u i ≠ x j ∧ u i ≠ y j ∧ v i ≠ x j ∧ v i ≠ y j) (z : V) :
    (simpleNames (swapGraph ⊥ x y u v)).deg z =
      demand x z + demand y z + (demand u z + demand v z) := by
  have xv (i j : I) : x i ≠ v j := Ne.symm (away j i).2.2.1
  have uy (i j : I) : u i ≠ y j := (away i j).2.1
  have row : (swapGraph ⊥ x y u v).neighborFinset z = linkRow x v z ∪ linkRow u y z := by
    ext w
    rw [mem_neighborFinset,swap_adj,mem_union,mem_linkRow,mem_linkRow]
    refine ⟨fun h => h.2.resolve_left (fun h => h.1),fun h => ⟨?_,Or.inr h⟩⟩
    exact h.elim (fun l => l.ne (fun i => xv i i)) (fun l => l.ne (fun i => uy i i))
  have dis : Disjoint (linkRow x v z) (linkRow u y z) :=
    disjoint_left.mpr fun _ a b => (mem_linkRow.mp a).separate (fun i j => (away j i).1)
      (fun i j => distinct j i) (mem_linkRow.mp b)
  rw [simpleNames_deg,← card_neighborFinset_eq_degree,row,card_union_of_disjoint dis,
    linkRow_card xv (fun _ _ _ e => iv e),linkRow_card uy (fun _ _ e _ => iu e)]
  unfold demand
  omega

end
end MultiTotal.Stage

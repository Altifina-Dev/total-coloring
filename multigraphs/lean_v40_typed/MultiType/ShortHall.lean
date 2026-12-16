import MultiOwner.Classes

/-! Hall's theorem for classes of order one or two and distinct
slots. The column cost is charged to vertices and the row cost
to the union of the forbidden sets in the class. -/

namespace MultiTotal.Slots.Short

open Finset Owners TotalColoring.Tight
open scoped Classical

variable {V X C : Type} [Fintype X] [DecidableEq C]

private theorem matching (A : X → X → Prop) {b : ℝ}
    (rows : ∀ i, ((omitted A i).card : ℝ) ≤ b)
    (cols : ∀ j, b ≤ ((column A j).card : ℝ)) :
    ∃ σ : Equiv.Perm X, ∀ i, A i (σ i) := by
  have hall (B : Finset X) : B.card ≤ (B.biUnion (column A)).card := by
    by_cases empty : B = ∅
    · simp [empty]
    by_cases small : (B.card : ℝ) ≤ b
    · obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr empty
      refine ((Nat.cast_le (α := ℝ)).mp (small.trans (cols j))).trans ?_
      exact card_le_card fun _ h => mem_biUnion.mpr ⟨j,hj,h⟩
    have full : B.biUnion (column A) = univ := by
      apply eq_univ_of_forall
      intro i
      by_contra miss
      have sub : B ⊆ omitted A i := fun j hj => mem_filter.mpr ⟨mem_univ _,fun ok =>
        miss (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,ok⟩⟩)⟩
      exact small ((Nat.cast_le.mpr (card_le_card sub)).trans (rows i))
    rw [full,card_univ]
    exact card_le_univ B
  obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' (column A)).mp hall
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩)
  refine ⟨e.symm,fun i => ?_⟩
  have step := (mem_filter.mp (ok (e.symm i))).2
  rwa [show f (e.symm i) = i from e.apply_symm_apply i] at step

theorem assign (S : Finset V) (U : X → Finset V) (bad : V → Finset C)
    (W : Finset C) {b q : ℝ} (size : Fintype.card X = W.card)
    (inside : ∀ i, U i ⊆ S) (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (positive : ∀ i, (U i).Nonempty) (two : ∀ i, (U i).card ≤ 2)
    (col : ∀ c ∈ W, ((S.filter fun x => c ∈ bad x).card:ℝ) ≤ q)
    (row : ∀ x ∈ S, ((bad x).card:ℝ) ≤ b/2) (room : b+q ≤ (Fintype.card X : ℝ)) :
    ∃ g : X ≃ ↥W, ∀ i, ∀ x ∈ U i, (g i).val ∉ bad x := by
  let e := Fintype.equivOfCardEq (show Fintype.card X = Fintype.card ↥W by
    rw [Fintype.card_coe,size])
  let slot (i : X) := (e i).val
  let A := allowed U bad slot
  have rows (i : X) : ((omitted A i).card:ℝ) ≤ b := by
    have sub : (omitted A i).image slot ⊆ (U i).biUnion bad := by
      intro c hc
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
      by_contra no
      exact (mem_filter.mp hj).2 fun v hv mem => no (mem_biUnion.mpr ⟨v,hv,mem⟩)
    have bound := (card_le_card sub).trans card_biUnion_le
    rw [card_image_of_injective _ (show Function.Injective slot from
      fun _ _ h => e.injective (Subtype.ext h))] at bound
    obtain ⟨x,hx⟩ := positive i
    have bn := (Nat.cast_nonneg _).trans (row x (inside i hx))
    have cap : ((U i).card : ℝ) ≤ 2 := by exact_mod_cast two i
    have pay := sum_le_sum (s := U i) fun x hx => row x (inside i hx)
    rw [sum_const,nsmul_eq_mul] at pay
    refine (Nat.cast_le.mpr bound).trans ?_
    rw [Nat.cast_sum]
    exact pay.trans ((mul_le_mul_of_nonneg_right cap bn).trans_eq (by ring))
  have cols (j : X) : b ≤ ((column A j).card:ℝ) := by
    have split := (Nat.cast_le (α := ℝ)).mpr (allowed_column S U bad slot inside apart j)
    rw [Nat.cast_add] at split
    change b ≤ ((column (allowed U bad slot) j).card:ℝ)
    have le : ((S.filter fun x => slot j ∈ bad x).card:ℝ) ≤ q := col _ (e j).property
    linarith only [split,room,le]
  obtain ⟨σ,ok⟩ := matching A rows cols
  exact ⟨σ.trans e,ok⟩

end MultiTotal.Slots.Short

import MultiTotalNext.PadUnion
import MultiTotalNext.RoundSpanning
import MultiTotalNext.RoundStageAllowance

/-!
## Virtual degree in the early matchings

Each surviving old name is counted at most once and is outside the
reserve. The right summand contributes at most the degree in the graph
of fresh virtual pairs. This argument only needs disjoint color classes.
-/

namespace MultiTotal.Stage

open Finset Graph
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] {d r : ℕ}

def virtualUse (C W : Finset E) (J : SimpleGraph V) [DecidableRel J.Adj] :
    Finset (↥C ⊕ J.edgeSet) :=
  univ.filter (fun e => match e with
    | .inl t => t.val ∈ W
    | .inr _ => True)

@[simp] theorem old_virtual (C W : Finset E) (J : SimpleGraph V) [DecidableRel J.Adj]
    (t : ↥C) : Sum.inl t ∈ virtualUse C W J ↔ t.val ∈ W := by
  simp [virtualUse]

@[simp] theorem new_virtual (C W : Finset E) (J : SimpleGraph V) [DecidableRel J.Adj]
    (e : J.edgeSet) : Sum.inr e ∈ virtualUse C W J := by
  simp [virtualUse]

variable [DecidableEq E]

theorem virtualUse_card (G : Graph V E) (C W : Finset E) (J : SimpleGraph V)
    [da : DecidableRel J.Adj] (x : V) :
    (((G.spanning C).overlay (simpleNames J)).star (virtualUse C W J) x).card =
      (G.star (C ∩ W) x).card + J.degree x := by
  have eq : da = fun x y => Classical.propDecidable (J.Adj x y) := Subsingleton.elim _ _
  subst da
  rw [← simpleNames_deg, deg, ← card_disjSum]
  let g : (↥C ⊕ J.edgeSet) → E ⊕ J.edgeSet := Sum.map Subtype.val id
  have inj : Function.Injective g := fun u v h => by
    cases u <;> cases v <;> simp [g] at h ⊢
    all_goals exact h
  refine card_bij (fun e _ => g e) ?_ (fun _ _ _ _ h => inj h) ?_
  · rintro (t | e) he
    · obtain ⟨hw,hit⟩ := mem_filter.mp he
      exact inl_mem_disjSum.mpr (mem_filter.mpr
        ⟨mem_inter.mpr ⟨t.property,(old_virtual C W J t).mp hw⟩,hit⟩)
    · exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩)
  · rintro (e | e) he
    · obtain ⟨hw,hit⟩ := G.mem_star.mp (inl_mem_disjSum.mp he)
      obtain ⟨hc,hw⟩ := mem_inter.mp hw
      exact ⟨.inl ⟨e,hc⟩,mem_filter.mpr ⟨(old_virtual C W J _).mpr hw,hit⟩,rfl⟩
    · exact ⟨.inr e,mem_filter.mpr
        ⟨new_virtual C W J e,(mem_filter.mp (inr_mem_disjSum.mp he)).2⟩,rfl⟩

omit [Fintype V] in
private theorem used_once {A : Type} [DecidableEq A] (H : Graph V A) (U : Finset A)
    {M : Fin r → Finset A} (dis : Pairwise fun i j => Disjoint (M i) (M j)) (x : V) :
    (∑ i, (H.star (M i ∩ U) x).card) ≤ (H.star U x).card := by
  let S := fun i => H.star (M i ∩ U) x
  have sub (i) : S i ⊆ M i := (filter_subset _ _).trans inter_subset_left
  have pair : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint S :=
    fun i _ j _ ne => (dis ne).mono (sub i) (sub j)
  rw [← card_biUnion pair]
  apply card_le_card
  intro e he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  obtain ⟨mem,hit⟩ := H.mem_star.mp hi
  exact H.mem_star.mpr ⟨(mem_inter.mp mem).2,hit⟩

variable [DecidableEq V]

theorem virtual_use (G : Graph V E) (W : Finset E) {C R : Finset E}
    {J : SimpleGraph V} [DecidableRel J.Adj] {M : Fin r → Finset (↥C ⊕ J.edgeSet)}
    (avoid : Disjoint C R) (degree : ∀ x, (J.degree x : ℝ) ≤ allowance d)
    (dis : Pairwise fun i j => Disjoint (M i) (M j)) (x : V) :
    (∑ i, ((((G.spanning C).overlay (simpleNames J)).star
      (M i ∩ virtualUse C W J) x).card : ℝ)) ≤
      (G.star W x).card - ((G.star (R ∩ W) x).card : ℝ) + allowance d := by
  have cost := used_once ((G.spanning C).overlay (simpleNames J)) (virtualUse C W J) dis x
  rw [virtualUse_card] at cost
  have sep : Disjoint (G.star (C ∩ W) x) (G.star (R ∩ W) x) :=
    avoid.mono ((filter_subset _ _).trans inter_subset_left)
      ((filter_subset _ _).trans inter_subset_left)
  have old : (G.star (C ∩ W) x).card + (G.star (R ∩ W) x).card ≤ (G.star W x).card := by
    rw [← card_union_of_disjoint sep]
    exact card_le_card (union_subset (filter_subset_filter _ inter_subset_right)
      (filter_subset_filter _ inter_subset_right))
  have raw := Nat.cast_le (α := ℝ) |>.mpr cost
  have cap := Nat.cast_le (α := ℝ) |>.mpr old
  rw [Nat.cast_sum, Nat.cast_add] at raw
  rw [Nat.cast_add] at cap
  linarith only [raw, cap, degree x]

theorem virtual_use_union (G : Graph V E) (W : Finset E) {C R F : Finset E}
    {J : SimpleGraph V} [DecidableRel J.Adj] {M : Fin r → Finset (↥C ⊕ J.edgeSet)}
    (avoid : Disjoint C (R ∪ F)) (degree : ∀ x, (J.degree x : ℝ) ≤ allowance d)
    (dis : Pairwise fun i j => Disjoint (M i) (M j)) (x : V) :
    (∑ i, ((((G.spanning C).overlay (simpleNames J)).star
      (M i ∩ virtualUse C W J) x).card : ℝ)) ≤
      (G.star W x).card - ((G.star (R ∩ W) x).card : ℝ) + allowance d :=
  virtual_use G W (avoid.mono_right subset_union_left) degree dis x

end
end MultiTotal.Stage

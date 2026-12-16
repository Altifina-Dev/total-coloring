import MultiSurvive.Family

/-! The selection in Section 14 uses the number of distinct
neighbors, before counting the surviving parallel names. -/

namespace MultiTotal.Contacts

open Finset Graph TotalColoring.Host TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I : Type} (G : Graph V E) [DecidableRel G.underlying.Adj] (P : Parts I V) (t : ℝ)

def Visible (d : ℕ) (i : I) : Prop :=
  ∃ x, P.exterior x ∧ (2*t*d ≤ degreeTo G.underlying (P.part i) x ∨
    2*t*d ≤ degreeTo G.underlying (P.part (P.opposite i)) x)

variable [Fintype E]

def Pick (small : I → Prop) (d : ℕ) (θ : ℝ) (i : I) : Prop :=
  small i ∧ Visible G P t d i ∧
    ∀ x, P.exterior x → G.edgeTo (P.part i ∪ P.part (P.opposite i)) x < (1-θ/2)*d

section Opposite

variable {G P t} {i : I} {small : I → Prop} {d : ℕ} {θ η : ℝ}

omit [Fintype E] in
theorem Visible.opposite (h : Visible G P t d i) : Visible G P t d (P.opposite i) := by
  obtain ⟨x,hx,left⟩ := h
  refine ⟨x,hx,?_⟩
  rw [P.inv,or_comm]
  exact left

theorem Pick.opposite (h : Pick G P t small d θ i) (bounds : G.SmallBounds P small d θ η) :
    Pick G P t small d θ (P.opposite i) := by
  refine ⟨bounds.paired i h.1,h.2.1.opposite,?_⟩
  rw [P.inv,union_comm]
  exact h.2.2

theorem ordinary (bounds : G.SmallBounds P small d θ η) (hi : small i)
    (fixed : P.opposite i = i) (tp : 0 < θ) (dp : 0 < d)
    (vis : Visible G P t d i) : Pick G P t small d θ i := by
  refine ⟨hi,vis,fun x hx => ?_⟩
  rw [fixed,union_idempotent]
  exact (bounds.exterior i hi x hx).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [tp]) (Nat.cast_pos.mpr dp))

end Opposite

omit [Fintype E] in
private theorem same_union {x : V} {i j : I}
    (hi : x ∈ P.part i ∪ P.part (P.opposite i))
    (hj : x ∈ P.part j ∪ P.part (P.opposite j)) :
    P.part i ∪ P.part (P.opposite i) = P.part j ∪ P.part (P.opposite j) := by
  rcases mem_union.mp hi with a | b <;> rcases mem_union.mp hj with c | e
  · rw [P.unique a c]
  · rw [P.unique a e,P.inv,union_comm]
  · rw [← P.unique b c,P.inv,union_comm]
  · rw [P.inv.injective (P.unique b e)]

theorem picks [Fintype I] {U : Type} (f : V ↪ U) (d : ℕ) (small : I → Prop) (θ : ℝ) :
    ∃ (J : Type) (_ : Fintype J) (W : J → Finset U),
      (Pairwise fun i l => Disjoint (W i) (W l)) ∧
      (∀ l, ∃ i, Pick G P t small d θ i ∧
        W l = (P.part i ∪ P.part (P.opposite i)).map f) ∧
      (∀ i, Pick G P t small d θ i →
        ∃ l, W l = (P.part i ∪ P.part (P.opposite i)).map f) := by
  let core (i : I) := (P.part i ∪ P.part (P.opposite i)).map f
  let family := (univ.filter (Pick G P t small d θ)).image core
  have chosen (l : ↥family) : ∃ i, Pick G P t small d θ i ∧ l.val = core i := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp l.property
    exact ⟨i,(mem_filter.mp hi).2,eq.symm⟩
  refine ⟨↥family,inferInstance,Subtype.val,?_,chosen,?_⟩
  · intro l m ne
    obtain ⟨i,_,li⟩ := chosen l
    obtain ⟨j,_,mj⟩ := chosen m
    rw [li,mj]
    refine disjoint_left.mpr fun x hi hj => ne (Subtype.ext ?_)
    obtain ⟨a,ha,eq⟩ := mem_map.mp hi
    obtain ⟨b,hb,eq'⟩ := mem_map.mp hj
    have same := f.injective (eq.trans eq'.symm)
    rw [li,mj]
    exact congrArg (Finset.map f) (same_union P ha (same.symm ▸ hb))
  · intro i hi
    exact ⟨⟨core i,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩,rfl⟩

end
end MultiTotal.Contacts

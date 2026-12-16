import MultiSurvive.Small
import MultiCut.Origin

/-! The groups use both shores at once. The image of the selected
indices therefore contains just one set for each selected core. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I : Type} (G : Graph V E) [DecidableRel G.underlying.Adj] (P : Parts I V)

def Visible (d : ℕ) (i : I) : Prop :=
  ∃ x, P.exterior x ∧ ((0.4:ℝ)*d ≤ degreeTo G.underlying (P.part i) x ∨
    (0.4:ℝ)*d ≤ degreeTo G.underlying (P.part (P.opposite i)) x)

variable [Fintype E]

def Pick (small : I → Prop) (d : ℕ) (θ : ℝ) (i : I) : Prop :=
  small i ∧
    ((P.opposite i = i ∧ (2*(P.part i).card < d+2 ∨ Visible G P d i)) ∨
      (P.opposite i ≠ i ∧ Visible G P d i ∧
        ∀ x, P.exterior x → G.edgeTo (P.part i ∪ P.part (P.opposite i)) x < (1-θ/2)*d))

section Opposite

variable {G P} {i : I} {small : I → Prop} {d : ℕ} {θ η : ℝ}

omit [Fintype E] in
theorem Visible.opposite (h : Visible G P d i) : Visible G P d (P.opposite i) := by
  obtain ⟨x,hx,left⟩ := h
  refine ⟨x,hx,?_⟩
  rw [P.inv,or_comm]
  exact left

theorem Pick.opposite (h : Pick G P small d θ i) (bounds : G.SmallBounds P small d θ η) :
    Pick G P small d θ (P.opposite i) := by
  by_cases fixed : P.opposite i = i
  · rwa [fixed]
  obtain ⟨_,vis,few⟩ := h.2.resolve_left (fun a => fixed a.1)
  refine ⟨bounds.paired i h.1,Or.inr ⟨?_,vis.opposite,?_⟩⟩
  · rw [P.inv]
    exact Ne.symm fixed
  · rw [P.inv,union_comm]
    exact few

theorem Pick.outside (h : Pick G P small d θ i) (bounds : G.SmallBounds P small d θ η)
    (tp : 0 ≤ θ) {x : V} (hx : P.exterior x) :
    G.edgeTo (P.part i ∪ P.part (P.opposite i)) x ≤ (1-θ/2)*d := by
  rcases h.2 with ⟨fix,_⟩ | ⟨_,_,few⟩
  · rw [fix,union_idempotent]
    exact (bounds.exterior i h.1 x hx).trans
      (mul_le_mul_of_nonneg_right (by linarith only [tp]) (Nat.cast_nonneg _))
  · exact (few x hx).le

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

theorem picks [Fintype V] [Fintype I] (N d : ℕ) (small : I → Prop) (θ : ℝ) :
    ∃ (J : Type) (_ : Fintype J) (W : J → Finset (↥(active G P N d))),
      (Pairwise fun i l => Disjoint (W i) (W l)) ∧
      (∀ l, ∃ i, Pick G P small d θ i ∧
        W l = (P.part i ∪ P.part (P.opposite i)).map (original G P N d)) ∧
      (∀ i, Pick G P small d θ i →
        ∃ l, W l = (P.part i ∪ P.part (P.opposite i)).map (original G P N d)) := by
  let core (i : I) := (P.part i ∪ P.part (P.opposite i)).map (original G P N d)
  let family := (univ.filter (Pick G P small d θ)).image core
  have chosen (l : ↥family) : ∃ i, Pick G P small d θ i ∧ l.val = core i := by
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
    have same := (original G P N d).injective (eq.trans eq'.symm)
    rw [li,mj]
    exact congrArg (Finset.map (original G P N d)) (same_union P ha (same.symm ▸ hb))
  · intro i hi
    exact ⟨⟨core i,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩,rfl⟩

end
end MultiTotal.Stage

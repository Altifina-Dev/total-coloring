import MultiMain.Allocate
import MultiMain.ProjectPairs

/-! Realize the projected colors by edge-disjoint matchings. The
additional graph consists of fresh pairs used by these colors, so its
degree is bounded by the number of additions seen in the projection. -/

namespace MultiTotal.Stage

open Finset Graph SimpleGraph TotalColoring.Round TotalColoring.Restore
open TotalColoring.Stages TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {F : SimpleGraph V} {T : Finset (Finset V)} {L Z : I → Finset V}
    {a : I → ℝ} {d N r n : ℕ} {γ : ℝ} {M : Fin r → SimpleGraph V} {b : V → ℕ}

omit [Fintype V] [DecidableEq V] in
private theorem present_name (G : Graph V E) {x y : V} (h : (G.view univ).Adj x y) :
    0 < (G.bundle x y).card := by
  obtain ⟨e,he,hj⟩ := h
  refine card_pos.mpr ⟨e,mem_filter.mpr ⟨he,?_⟩⟩
  have ne := G.ne e
  unfold Joins at hj
  unfold Inc
  grind

theorem realize (thin : ∀ i, Thin (M i))
    (pairs : ∀ x y, times M x y ≤ (G.bundle x y).card ∨ (times M x y ≤ 1 ∧ NewPair F L Z x y))
    (load : ∀ x, (added (G.view univ) M x : ℝ) ≤ n * (3 * err d)) :
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj),
      (∀ x y, J.Adj x y → NewPair F L Z x y) ∧
      (∀ x, (J.degree x : ℝ) ≤ n * (3 * err d)) ∧
      ∃ R : Fin r → Finset (E ⊕ J.edgeSet),
        (∀ i, (G.overlay (simpleNames J)).Matching (R i)) ∧
        (Pairwise fun i j => Disjoint (R i) (R j)) ∧
        (∀ i, (G.overlay (simpleNames J)).view (R i) = M i) ∧
        (∀ x, Round.missed (G.overlay (simpleNames J)) R x = requests M x) := by
  let J := selected M \ G.view univ
  have pos (x y) (h : (selected M).Adj x y) : 0 < times M x y := by
    obtain ⟨i,hi⟩ := h
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have safe (x y) (h : J.Adj x y) : NewPair F L Z x y := by
    rcases pairs x y with ok | add
    · exact (h.2 (bundle_edge x y ((pos x y h.1).trans_le ok))).elim
    · exact add.2
  have fit (x y) : times M x y ≤ ((G.overlay (simpleNames J)).bundle x y).card := by
    rw [overlay_bundle]
    rcases pairs x y with ok | add
    · exact ok.trans (Nat.le_add_right _ _)
    by_cases nonzero : 0 < times M x y
    · by_cases used : (G.view univ).Adj x y
      · have atLeast := present_name G used
        exact add.1.trans ((show 1 ≤ _ from atLeast).trans (Nat.le_add_right _ _))
      · obtain ⟨i,hi⟩ := card_pos.mp nonzero
        have h : J.Adj x y := ⟨⟨i,(mem_filter.mp hi).2⟩,used⟩
        let e : J.edgeSet := ⟨s(x,y),J.mem_edgeSet.mpr h⟩
        have atLeast : 0 < ((simpleNames J).bundle x y).card := by
          have eq := simpleNames_pair J e
          change s((simpleNames J).a e,(simpleNames J).b e) = s(x,y) at eq
          rw [Sym2.eq_iff] at eq
          apply present_name
          exact ⟨e,mem_univ _,eq⟩
        exact add.1.trans ((show 1 ≤ _ from atLeast).trans (Nat.le_add_left _ _))
    · omega
  obtain ⟨R,matchings,disj,support⟩ := allocate (G.overlay (simpleNames J)) M thin fit
  refine ⟨J,inferInstance,safe,?_,R,matchings,disj,support,?_⟩
  · intro x
    have row : J.neighborFinset x = (selected M).neighborFinset x \ (G.view univ).neighborFinset x := by
      ext y
      simp only [mem_sdiff,mem_neighborFinset]
      rfl
    rw [← card_neighborFinset_eq_degree,row]
    exact load x
  · intro x
    rw [← requests_view,funext support]

theorem Projected.named (out : Projected G F T L Z a M b d N n γ) :
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj),
      (∀ x y, J.Adj x y → NewPair F L Z x y) ∧
      (∀ x, (J.degree x : ℝ) ≤ n * (3 * err d)) ∧
      ∃ R : Fin r → Finset (E ⊕ J.edgeSet),
        (∀ i, (G.overlay (simpleNames J)).Matching (R i)) ∧
        (Pairwise fun i j => Disjoint (R i) (R j)) ∧
        (∀ i, (G.overlay (simpleNames J)).view (R i) = M i) ∧
        (∀ x, Round.missed (G.overlay (simpleNames J)) R x = requests M x) :=
  realize out.thin out.pairs out.load

end
end MultiTotal.Stage

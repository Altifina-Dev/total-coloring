import MultiMain.StageExchange

/-! The retained original names in each new copy. The tags distinguish
all parallel names, newly inserted virtual edges and joins across copies.
The non-original degree therefore increases by at most the number of
added incidences. -/

namespace MultiTotal.Stage

open Finset TotalColoring.Split TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E F : Type} [Fintype V] [Fintype F] [DecidableEq E]
    {G : Graph V E} {C K A D : Finset E} {X : Graph V F} {q : V → ℕ}
    {d l : ℕ} [NeZero d] {θ γ : ℝ}

abbrev SuccessorEdge (C K : Finset E) (F : Type) (q : V → ℕ) (d : ℕ) [NeZero d] :=
  (Copies d × (↥(C \ K) ⊕ F)) ⊕ (Graph.joins (d := d) q).edgeSet

def originals (C K D : Finset E) (F : Type) [Fintype F] (q : V → ℕ) (d : ℕ) [NeZero d] :
    Finset (SuccessorEdge C K F q d) :=
  univ.filter fun e => match e with
    | .inl (_, .inl z) => z.val ∈ D
    | _ => False

theorem originals_card (G : Graph V E) (C K D : Finset E) (X : Graph V F)
    (q : V → ℕ) (d : ℕ) [NeZero d] (i : Copies d) (x : V) :
    ((successor G C K X q d).star (originals C K D F q d) (i,x)).card =
      (G.star ((C \ K) ∩ D) x).card := by
  symm
  let f (z : E) (hz : z ∈ G.star ((C \ K) ∩ D) x) : SuccessorEdge C K F q d :=
    .inl (i, .inl ⟨z, (mem_inter.mp (G.mem_star.mp hz).1).1⟩)
  apply card_bij f
  · intro z hz
    obtain ⟨he,ha⟩ := G.mem_star.mp hz
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_inter.mp he).2⟩, ?_⟩
    change (i,G.a z) = (i,x) ∨ (i,G.b z) = (i,x)
    simpa only [Graph.Inc, Prod.mk.injEq, true_and] using ha
  · intro z hz w hw h
    exact congrArg Subtype.val (Sum.inl.inj (Prod.mk.inj (Sum.inl.inj h)).2)
  · rintro (⟨j, z | e⟩ | e) he
    · obtain ⟨ho,ha⟩ := mem_filter.mp he
      have hd : z.val ∈ D := (mem_filter.mp ho).2
      change (j,G.a z.val) = (i,x) ∨ (j,G.b z.val) = (i,x) at ha
      simp only [Prod.mk.injEq] at ha
      have hi : j = i := by tauto
      subst j
      exact ⟨z.val, G.mem_star.mpr ⟨mem_inter.mpr ⟨z.property, hd⟩, by unfold Graph.Inc; tauto⟩, rfl⟩
    · exact False.elim (mem_filter.mp (mem_filter.mp he).1).2
    · exact False.elim (mem_filter.mp (mem_filter.mp he).1).2

theorem originals_extra (lo : ∀ x, q x ≤ d) (i : Copies d) (x : V) :
    ((successor G C K X q d).star (univ \ originals C K D F q d) (i,x)).card =
      (G.star ((C \ K) \ D) x).card + X.deg x + q x := by
  have before := Factor.retained G (C \ K) D x
  have after := Factor.retained (successor G C K X q d) univ
    (originals C K D F q d) (i,x)
  have deg : (successor G C K X q d).deg (i,x) =
      (G.star (C \ K) x).card + X.deg x + q x := by
    rw [successor, Graph.restored_degree _ _ lo, repaired, Graph.overlay_deg, Graph.spanning_deg]
  rw [univ_inter, originals_card, ← Graph.deg, deg] at after
  omega

theorem originals_budget (sub : C ⊆ A) (lo : ∀ x, q x ≤ d)
    (used : ∀ x, ((G.star (A \ D) x).card : ℝ) ≤ changes d l θ γ)
    (cost : ∀ x, (X.deg x : ℝ) + q x ≤ 3 * err d) (v : Copies d × V) :
    (((successor G C K X q d).star (univ \ originals C K D F q d) v).card : ℝ) ≤
      changes d (l+1) θ γ := by
  obtain ⟨i,x⟩ := v
  have inc : G.star ((C \ K) \ D) x ⊆ G.star (A \ D) x := by
    refine filter_subset_filter _ ?_
    intro z hz
    obtain ⟨hz, out⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp hz).1, out⟩
  have bound := (Nat.cast_le.mpr (card_le_card inc)).trans (used x)
  rw [originals_extra lo, Nat.cast_add, Nat.cast_add]
  unfold changes at bound ⊢
  push_cast
  linarith only [bound, cost x, show 0 ≤ err d by unfold err; positivity]

end
end MultiTotal.Stage

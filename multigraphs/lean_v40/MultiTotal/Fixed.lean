import MultiTotal.Regular
import Mathlib.Data.Fintype.Option

/-!
# Section 14, reduction for fixed multiplicity

Adjoin a disjoint star of the desired degree and use Lemma 2.1. The star
can also be included when the degree is unchanged, even if it is zero.
-/

namespace MultiTotal

open Finset
open scoped Classical
noncomputable section

namespace Graph

variable {V E : Type} (G : Graph V E) {d : ℕ}

private def withStar (d : ℕ) : Graph (V ⊕ Option (Fin d)) (E ⊕ Fin d) where
  a := Sum.elim (fun e => .inl (G.a e)) (fun _ => .inr none)
  b := Sum.elim (fun e => .inl (G.b e)) (fun i => .inr (some i))
  ne := by
    rintro (e | i)
    · exact fun h => G.ne _ (Sum.inl.inj h)
    · exact fun h => (Option.some_ne_none i) (Sum.inr.inj h.symm)

private theorem induced_withStar (d : ℕ) : G.Induced (G.withStar d) := by
  refine ⟨Sum.inl, Sum.inl, Sum.inl_injective, Sum.inl_injective, fun _ => rfl,
    fun _ => rfl, ?_⟩
  rintro (e | i) ⟨_, h⟩ _
  · exact ⟨e, rfl⟩
  · exact (Sum.inl_ne_inr h).elim

private theorem old_iff (v : V) (e : E) :
    (G.withStar d).Inc (.inl v) (.inl e) ↔ G.Inc v e := by
  simp [Inc, withStar]

variable [Fintype E]

private theorem index_withStar (hk : d ≤ G.index) : (G.withStar d).index = G.index := by
  apply le_antisymm _ (G.induced_withStar d).index_le
  obtain ⟨c, hc, hr⟩ := G.edges_index
  refine Edges.index_le (G := G.withStar d) ⟨Sum.elim c Fin.val, ?_, ?_⟩
  · rintro (v | w) e he f hf eq
    · rcases e with e | i <;> rcases f with f | j
      · have hi := (G.old_iff v e).mp (((G.withStar d).mem_star.mp he).2)
        have hj := (G.old_iff v f).mp (((G.withStar d).mem_star.mp hf).2)
        exact congrArg Sum.inl (hc v (G.mem_star.mpr ⟨mem_univ _, hi⟩)
          (G.mem_star.mpr ⟨mem_univ _, hj⟩) eq)
      · simp [Inc, withStar] at hf
      · simp [Inc, withStar] at he
      · simp [Inc, withStar] at he
    · rcases e with e | i <;> rcases f with f | j
      · simp [Inc, withStar] at he
      · simp [Inc, withStar] at he
      · simp [Inc, withStar] at hf
      · exact congrArg Sum.inr (Fin.ext eq)
  · rintro (e | i)
    · exact hr e
    · exact i.isLt.trans_le hk

variable [Fintype V]

private theorem delta_withStar (hd : G.delta ≤ d) : (G.withStar d).delta = d := by
  have root : (G.withStar d).deg (.inr none) = d := by
    have eq : (G.withStar d).star univ (.inr none) =
        (univ : Finset (Fin d)).image Sum.inr := by
      ext e
      rcases e with e | i <;> simp [Inc, withStar]
    rw [deg, eq, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  apply le_antisymm _ (root.ge.trans ((G.withStar d).deg_le _))
  apply Finset.sup_le
  rintro (v | w) _
  · have sub : (G.withStar d).star univ (.inl v) ⊆ (G.star univ v).image Sum.inl := by
      rintro (e | i) h
      · exact mem_image.mpr ⟨e, G.mem_star.mpr
          ⟨mem_univ _, (G.old_iff _ _).mp (((G.withStar d).mem_star.mp h).2)⟩, rfl⟩
      · simp [Inc, withStar] at h
    exact (card_le_card sub).trans (card_image_le.trans ((G.deg_le v).trans hd))
  · have sub : (G.withStar d).star univ (.inr w) ⊆ (univ : Finset (Fin d)).image Sum.inr := by
      rintro (e | i) h
      · simp [Inc, withStar] at h
      · exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))

private theorem parts {A B : Type} [Fintype B] {H : Graph A B} {x y : A} {e : B}
    (h : e ∈ H.bundle x y) : x ≠ y ∧ H.Inc x e ∧ H.Inc y e := (mem_filter.mp h).2

private theorem mu_withStar (d : ℕ) : (G.withStar d).mu ≤ max 1 G.mu := by
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro y _
  by_cases h : ∃ v w : V, x = .inl v ∧ y = .inl w
  · obtain ⟨v, w, rfl, rfl⟩ := h
    have sub : (G.withStar d).bundle (.inl v) (.inl w) ⊆ (G.bundle v w).image Sum.inl := by
      rintro (e | i) he
      · obtain ⟨ne, hv, hw⟩ := parts he
        exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, fun eq => ne (by rw [eq]),
          (G.old_iff _ _).mp hv, (G.old_iff _ _).mp hw⟩, rfl⟩
      · have hv := (parts he).2.1
        simp [Inc, withStar] at hv
    exact (card_le_card sub).trans
      (card_image_le.trans ((G.bundle_le v w).trans (le_max_right _ _)))
  · have right {e : E ⊕ Fin d} (he : e ∈ (G.withStar d).bundle x y) :
        ∃ i, e = .inr i := by
      rcases e with e | i
      · obtain ⟨_, hx, hy⟩ := parts he
        rcases hx with hx | hx <;> rcases hy with hy | hy <;>
          exact (h ⟨_, _, hx.symm, hy.symm⟩).elim
      · exact ⟨i, rfl⟩
    apply le_trans _ (le_max_left _ _)
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨i, rfl⟩ := right he
    obtain ⟨j, rfl⟩ := right hf
    obtain ⟨ne, hx, hy⟩ := parts he
    obtain ⟨_, hx', hy'⟩ := parts hf
    have unique (v : V ⊕ Option (Fin d)) (hv : v ≠ .inr none)
        (hi : (G.withStar d).Inc v (.inr i)) (hj : (G.withStar d).Inc v (.inr j)) : i = j :=
      Option.some.inj (Sum.inr.inj ((hi.resolve_left hv.symm).trans (hj.resolve_left hv.symm).symm))
    by_cases hz : x = .inr none
    · have hne : y ≠ .inr none := fun h' => ne (hz.trans h'.symm)
      exact congrArg Sum.inr (unique y hne hy hy')
    · exact congrArg Sum.inr (unique x hz hx hx')

/-- Every target degree between the maximum degree and the edge index
admits an induced regular extension with the same edge index. -/
theorem regularize_at (hd : G.delta ≤ d) (hk : d ≤ G.index) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (H : Graph W F),
      G.Induced H ∧ (∀ w, H.deg w = d) ∧ H.delta = d ∧
      H.mu ≤ max 1 G.mu ∧ H.index = G.index := by
  obtain ⟨W, F, hW, hF, H, hi, hreg, hdeg, hm, hi'⟩ := (G.withStar d).regularize
  have eq := G.delta_withStar hd
  exact ⟨W, F, hW, hF, H, (G.induced_withStar d).trans hi, fun w => (hreg w).trans eq,
    hdeg.trans eq, hm.trans (max_le (le_max_left _ _) (G.mu_withStar d)),
    hi'.trans (G.index_withStar hk)⟩

end Graph

/-- The remaining regular case in Section 14 at the same threshold D. -/
def Fixed16 (m D : ℕ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
    (∀ v, G.deg v = G.delta) → G.mu ≤ m → D ≤ G.delta →
      G.index ≤ G.delta + 1 → G.chi ≤ G.delta + 2

theorem Fixed16.bound {V E : Type} [Fintype V] [Fintype E] {m D : ℕ}
    (step : Fixed16 m D) (hm : 0 < m) (G : Graph V E)
    (hmu : G.mu ≤ m) (hd : D ≤ max G.delta (G.index - 1)) :
    G.chi ≤ max (G.delta + 2) (G.index + 1) := by
  let d := max G.delta (G.index - 1)
  have up : d ≤ G.index := max_le G.delta_le_index (Nat.sub_le _ _)
  obtain ⟨W, F, hW, hF, H, hi, hreg, hdeg, hmult, hk⟩ :=
    G.regularize_at (d := d) (le_max_left _ _) up
  have hr (w : W) := (hreg w).trans hdeg.symm
  have hd' : D ≤ H.delta := hd.trans hdeg.ge
  have hk' : H.index ≤ H.delta + 1 := by unfold d at hdeg; omega
  have bound := step H hr (hmult.trans (max_le hm hmu)) hd' hk'
  apply hi.chi_le.trans
  unfold d at hdeg
  omega

theorem theorem16_of_fixed
    (step : ∀ m : ℕ, 0 < m → ∃ D : ℕ, 0 < D ∧ Fixed16 m D) : Theorem16 := by
  intro m hm
  obtain ⟨D, hD, h⟩ := step m hm
  exact ⟨D, hD, fun G => h.bound hm G⟩

end
end MultiTotal

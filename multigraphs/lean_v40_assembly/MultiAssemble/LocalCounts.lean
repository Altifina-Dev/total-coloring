import MultiTotalNext.FirstShape

/-! Transport incidence and color counts to vertex and edge subtypes.
All edge counts refer to names, so this also retains parallel copies. -/

namespace MultiTotal

open Finset Overfull
open scoped Classical
noncomputable section

variable {V E C : Type} {q : ℕ}

namespace RetainedCore

variable {G : Graph V E} (K : RetainedCore G q)

private theorem from_bundle [Fintype E] {x y : V} {e : E}
    (he : e ∈ G.bundle x y) : x ≠ y ∧ G.Inc x e ∧ G.Inc y e :=
  (mem_filter.mp he).2

theorem retained_mu [Fintype V] [Fintype E] : K.graph.mu ≤ G.mu := by
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro y _
  refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
    (G.bundle_le x.val y.val)
  intro e he
  obtain ⟨ne, hx, hy⟩ := from_bundle (G := K.graph) (x := x) (y := y) (e := e) he
  exact mem_filter.mpr ⟨mem_univ _, fun eq => ne (Subtype.ext eq),
    (K.inc_iff x e).mp hx, (K.inc_iff y e).mp hy⟩

theorem retained_deg (x : ↥K.vertices) :
    K.graph.deg x = (G.star K.edges x.val).card := by
  unfold Graph.deg
  apply card_bij (fun e _ => e.val)
  · intro e he
    exact G.mem_star.mpr ⟨e.property, (K.inc_iff x e).mp (K.graph.mem_star.mp he).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro e he
    obtain ⟨sub, inc⟩ := G.mem_star.mp he
    exact ⟨⟨e,sub⟩, K.graph.mem_star.mpr ⟨mem_univ _, (K.inc_iff x _).mpr inc⟩, rfl⟩

end RetainedCore

namespace Graph

variable [DecidableEq C] (P : V → Finset C) (e : C ≃ Fin q)

omit [DecidableEq C] in
theorem numbered_row (x : V) :
    ((q - ((P x).image e).card : ℕ) : ℝ) = (q : ℝ) - (P x).card := by
  have bound : ((P x).image e).card ≤ q := by
    simpa only [Fintype.card_fin] using card_le_univ ((P x).image e)
  rw [Nat.cast_sub bound, card_image_of_injective _ e.injective]

private theorem counted {U S : Finset V} (Y : Finset ↥U) (incl : S ⊆ U)
    (same : ∀ x : ↥U, x ∈ Y ↔ x.val ∈ S) (c : C)
    (D : DecidablePred fun x : ↥U => e c ∈ (P x.val).image e) :
    (@Finset.filter _ (fun x : ↥U => e c ∈ (P x.val).image e) D Y).card =
      (S.filter fun x => c ∈ P x).card := by
  apply card_bij (fun x _ => x.val)
  · intro x hx
    obtain ⟨hy, hc⟩ := mem_filter.mp hx
    obtain ⟨b, hb, he⟩ := mem_image.mp hc
    exact mem_filter.mpr ⟨(same x).mp hy, e.injective he ▸ hb⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro x hx
    obtain ⟨hs, hc⟩ := mem_filter.mp hx
    exact ⟨⟨x, incl hs⟩, mem_filter.mpr ⟨(same _).mpr hs, mem_image_of_mem e hc⟩, rfl⟩

private theorem absent (S : Finset V) (c : C) :
    S.card - (S.filter fun x => c ∈ P x).card = (S.filter fun x => c ∉ P x).card := by
  have h := card_filter_add_card_filter_not (s := S) (fun x => c ∈ P x)
  omega

theorem ordinary_columns (S : Finset V) (δ : ℝ)
    (even : ∀ c, Even (S.filter fun x => c ∈ P x).card)
    (columns : ∀ c, ((S.filter fun x => c ∉ P x).card : ℝ) ≤ δ * S.card) :
    let Q := fun x : ↥S => (P x.val).image e
    Palette.balancedColumns Q .ordinary ∧ Palette.columnMissing .ordinary Q δ := by
  have same (x : ↥S) : x ∈ (univ : Finset ↥S) ↔ x.val ∈ S :=
    iff_of_true (mem_univ _) x.property
  dsimp only
  constructor
  · rw [Palette.balancedColumns]
    intro i
    obtain ⟨c, rfl⟩ := e.surjective i
    rw [counted P e univ (Subset.refl S) same c]
    exact even c
  · rw [Palette.columnMissing]
    intro i
    obtain ⟨c, rfl⟩ := e.surjective i
    rw [CoreShape.size, Fintype.card_coe, counted P e univ (Subset.refl S) same c,
      absent]
    exact columns c

theorem shore_columns (S T : Finset V) (δ : ℝ)
    (even : S = T → ∀ c, Even (S.filter fun x => c ∈ P x).card)
    (balance : S ≠ T → ∀ c, (S.filter fun x => c ∈ P x).card =
      (T.filter fun x => c ∈ P x).card)
    (colS : ∀ c, ((S.filter fun x => c ∉ P x).card : ℝ) ≤ δ * (max S.card T.card : ℕ))
    (colT : ∀ c, ((T.filter fun x => c ∉ P x).card : ℝ) ≤ δ * (max S.card T.card : ℕ)) :
    let Q := fun x : ↥(S ∪ T) => (P x.val).image e
    Palette.balancedColumns Q (shoreShape S T) ∧ Palette.columnMissing (shoreShape S T) Q δ := by
  dsimp only
  unfold shoreShape
  split
  · next eq =>
      apply ordinary_columns
      · simpa only [eq, union_idempotent] using even eq
      · simpa only [eq, union_idempotent, max_self] using colS
  · next ne =>
      have left := counted P e (shore (S ∪ T) S) subset_union_left (fun _ => mem_shore)
      have right := counted P e (shore (S ∪ T) T) subset_union_right (fun _ => mem_shore)
      constructor
      · rw [Palette.balancedColumns]
        intro i
        obtain ⟨c, rfl⟩ := e.surjective i
        rw [left c, right c]
        exact balance ne c
      · rw [Palette.columnMissing]
        intro i
        obtain ⟨c, rfl⟩ := e.surjective i
        rw [CoreShape.size, card_shore subset_union_left, card_shore subset_union_right,
          left c, right c, absent, absent]
        exact ⟨colS c, colT c⟩

end Graph
end
end MultiTotal

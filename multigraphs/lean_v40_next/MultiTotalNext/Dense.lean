import MultiTotalNext.DenseRepack

/-! Lemma 6.2. The exchange works for every admission rule containing the
typed competitors. In particular it allows the additional tight and small
cores. It also works before any absorptions. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E)

/-- Both density gaps. The second alternative permits additional vertices
from enlarged cores. Only whole original cores may be replaced. -/
def DensityGaps (D N : ℕ) (β γ : ℝ) (Y : Finset V) (P : Finset (Finset V)) : Prop :=
  ∀ U ⊆ Y, U.Nonempty → U.card ≤ N*D →
    (Disjoint U (covered P) ∨ (Whole P U ∧ γ*D/4 ≤ ((U \ covered P).card : ℝ))) →
    2*((G.inside U).card : ℝ) ≤ (1-β)*D*U.card

theorem lemma_6_2 {t n N : ℕ} (ht : 0 < t) (hn : 0 < n) (hN : 0 < N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (D : ℕ),
      0 < D → G.delta ≤ D → G.mu ≤ t → ∀ γ : ℝ, 10 < γ*n →
      ∀ (admit : Finset V → Prop), (∀ S, G.Competitor D n N J α S → admit S) →
      ∀ (Y : Finset V) (P : Finset (Finset V)), Maximum admit Y P → G.DensityGaps D N β γ Y P := by
  obtain ⟨J,hJ,β,bp,bs,pack⟩ := dense_repacking ht hn hN α pos
  refine ⟨J,hJ,β,bp,bs,?_⟩
  intro V E _ _ G D dp bound mult γ gp admit allowed Y P maximal U sub ne small kind
  by_contra! dense
  obtain ⟨Q,hQ,exc⟩ := pack G D dp bound mult U small dense.le
  have valid : Packing admit U Q := ⟨hQ.disjoint,hQ.inside,fun W h => allowed W (hQ.valid W h)⟩
  have whole : Whole P U := by
    rcases kind with dis | h
    · exact fun W hw => Or.inl (dis.mono_right (fun _ hx => mem_covered.mpr ⟨W,hw,hx⟩))
    · exact h.1
  have exch := maximal.exchange sub whole valid
  have left : 2*n*t*(U \ covered P).card ≤ D :=
    (Nat.mul_le_mul_left _ (show (U \ covered P).card ≤ U.card - (covered Q).card by omega)).trans exc
  have up : 0 < (U.card : ℝ) := by exact_mod_cast card_pos.mpr ne
  have dp' : (0:ℝ) < D := by positivity
  rcases kind with dis | many
  · rw [sdiff_eq_self_of_disjoint dis] at left
    have le : 2*t*U.card ≤ D := by
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2*n))).trans left
    have cap : 2*((G.inside U).card : ℝ) ≤ (t:ℝ)*U.card*U.card := by
      exact_mod_cast (G.inside_le_mu U mult).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have le' : (2:ℝ)*t*U.card ≤ D := by exact_mod_cast le
    nlinarith only [cap,dense,mul_le_mul_of_nonneg_right le' up.le,
      mul_le_mul_of_nonneg_right bs (mul_pos dp' up).le]
  · have le : 2*n*(U \ covered P).card ≤ D :=
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right (2*n) ht)).trans left
    have le' : (2:ℝ)*n*(U \ covered P).card ≤ D := by exact_mod_cast le
    nlinarith only [le',mul_lt_mul_of_pos_right gp dp',dp',
      mul_le_mul_of_nonneg_left many.2 (Nat.cast_nonneg n (α := ℝ))]

theorem DensityGaps.exterior {D N : ℕ} {β γ : ℝ} {Y X : Finset V} {P : Finset (Finset V)}
    (h : G.DensityGaps D N β γ Y P) (outside : X ⊆ Y \ covered P)
    (U : Finset V) (sub : U ⊆ X) (ne : U.Nonempty) (sm : U.card ≤ N*D) :
    2*((G.inside U).card : ℝ) ≤ (1-β)*D*U.card :=
  h U ((sub.trans outside).trans sdiff_subset) ne sm
    (Or.inl (disjoint_left.mpr fun _ hu => (mem_sdiff.mp (outside (sub hu))).2))

theorem DensityGaps.enlarged {D N : ℕ} {β γ : ℝ} {Y X A : Finset V} {P : Finset (Finset V)}
    (h : G.DensityGaps D N β γ Y P) (outside : X ⊆ Y \ covered P)
    (inside : A ⊆ Y) (whole : Whole P A) (many : γ*D/4 ≤ (X.card : ℝ))
    (ne : (A ∪ X).Nonempty) (sm : (A ∪ X).card ≤ N*D) :
    2*((G.inside (A ∪ X)).card : ℝ) ≤ (1-β)*D*(A ∪ X).card := by
  refine h _ (union_subset inside (outside.trans sdiff_subset)) ne sm (Or.inr ⟨?_,?_⟩)
  · intro W hw
    rcases whole W hw with dis | sub
    · left
      apply disjoint_union_left.mpr
      exact ⟨dis, disjoint_left.mpr fun x hx hx' =>
        (mem_sdiff.mp (outside hx)).2 (mem_covered.mpr ⟨W,hw,hx'⟩)⟩
    · exact Or.inr (sub.trans subset_union_left)
  · apply many.trans
    exact Nat.cast_le.mpr (card_le_card fun _ hx =>
      mem_sdiff.mpr ⟨mem_union_right _ hx,(mem_sdiff.mp (outside hx)).2⟩)

end
end MultiTotal.Graph

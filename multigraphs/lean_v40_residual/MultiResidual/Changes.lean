import MultiResidual.Charge

/-! The two rounds together lose at most one old incidence in
each color whose star changes. The same loss bound applies when
we retain just the reserve from a chosen class of names. -/

namespace MultiTotal.Residual

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {t : ℕ} [DecidableEq E] (G : Graph V E)
    {U Y : Fin t → Finset E}

theorem changed (old : ∀ c, G.Matching (U c))
    (sep : Pairwise fun i j => Disjoint (U i) (U j))
    (sep' : Pairwise fun i j => Disjoint (Y i) (Y j))
    (x : V) {a : ℝ}
    (cap : ((univ.filter fun c => G.star (Y c) x ≠ G.star (U c) x).card:ℝ) ≤ a) :
    ((G.star (univ.biUnion U) x).card:ℝ) ≤ (G.star (univ.biUnion Y) x).card + a := by
  rw [star_sum G U sep,star_sum G Y sep']
  refine le_trans ?_ (add_le_add le_rfl cap)
  rw [← sum_boole,← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  by_cases eq : G.star (Y c) x = G.star (U c) x
  · rw [eq]
    exact le_add_of_nonneg_right (by split <;> norm_num)
  · split
    case isFalse h => exact (h eq).elim
    have bound : ((G.star (U c) x).card:ℝ) ≤ 1 := by exact_mod_cast old c x
    exact bound.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem split_sub {S L : Finset E} (sub : L ⊆ S) (x : V) :
    ((G.star (S \ L) x).card:ℝ) + (G.star L x).card = (G.star S x).card := by
  simpa only [inter_eq_right.mpr sub] using star_split G S L x

theorem costs {S : Finset E} (sub : ∀ c, Y c ⊆ S)
    (old : ∀ c, G.Matching (U c))
    (sep : Pairwise fun i j => Disjoint (U i) (U j))
    (sep' : Pairwise fun i j => Disjoint (Y i) (Y j))
    (x : V) {a : ℝ}
    (cap : ((univ.filter fun c => G.star (Y c) x ≠ G.star (U c) x).card:ℝ) ≤ a) :
    ((G.star (S \ univ.biUnion Y) x).card:ℝ) + (G.star (univ.biUnion U) x).card ≤
    (G.star S x).card + a := by
  have incl : univ.biUnion Y ⊆ S := biUnion_subset.mpr fun c _ => sub c
  linarith only [split_sub G incl x,changed G old sep sep' x cap]

theorem reserve_cost {S R O : Finset E} {W : Fin t → Finset E} (sub : R ⊆ S)
    (x : V) {a : ℝ} (cap : ((G.star (R ∩ (univ.biUnion W ∪ univ.biUnion Y)) x).card:ℝ) ≤ a) :
    ((G.star (R ∩ O) x).card:ℝ) ≤
      (G.star ((R ∩ O) ∩ (S \ univ.biUnion Y)) x).card + a := by
  have keep : (R ∩ O) \ univ.biUnion Y ⊆ (R ∩ O) ∩ (S \ univ.biUnion Y) := by
    intro e he
    obtain ⟨h,n⟩ := mem_sdiff.mp he
    exact mem_inter.mpr ⟨h,mem_sdiff.mpr ⟨sub (mem_inter.mp h).1,n⟩⟩
  have lose : (R ∩ O) ∩ univ.biUnion Y ⊆ R ∩ (univ.biUnion W ∪ univ.biUnion Y) :=
    inter_subset_inter inter_subset_left subset_union_right
  rw [← star_split G (R ∩ O) (univ.biUnion Y)]
  exact add_le_add (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ keep)))
    ((Nat.cast_le.mpr (card_le_card (filter_subset_filter _ lose))).trans cap)

end
end MultiTotal.Residual

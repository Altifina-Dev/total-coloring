import MultiRounding.Named
import MultiRounding.Usage
import MultiRounding.Lift

/-! When a tested name disappears, its first endpoint lies in the
closed neighborhood of the deletion sites. One hit per layer
suffices for a test with at most one name in each matching. -/

namespace MultiTotal.Rounding

open Finset TotalColoring TotalColoring.Round
open scoped Classical

variable {V E I : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [DecidableEq E] (G : Graph V E) (M : I → Finset E)

theorem drop_usage (H : SimpleGraph (I × V)) (sub : tower G M ≤ H)
    (U : Finset (I × V)) (R : Finset E) (cap : ∀ i, (M i ∩ R).card ≤ 1) :
    0 ≤ usage M R - usage (eraseSites G M U) R ∧
    usage M R - usage (eraseSites G M U) R ≤ (layers I (scope G R) ∩ near H U).card := by
  let T := layers I (scope G R) ∩ near H U
  let W := T.image Prod.fst
  have monotone (i) : (eraseSites G M U i ∩ R).card ≤ (M i ∩ R).card :=
    card_le_card (inter_subset_inter (eraseSites_sub G M U i) (Subset.refl _))
  have same (i) (hi : i ∉ W) : M i ∩ R ⊆ eraseSites G M U i ∩ R := by
    intro e he
    obtain ⟨hm,hr⟩ := mem_inter.mp he
    have away : (i,G.a e) ∉ near H U := by
      intro hx
      exact hi (mem_image.mpr ⟨(i,G.a e),mem_inter.mpr
        ⟨mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hr⟩,hx⟩,rfl⟩)
    have adj : H.Adj (i,G.a e) (i,G.b e) :=
      sub ⟨rfl,e,hm,Or.inl ⟨rfl,rfl⟩⟩
    exact mem_inter.mpr ⟨(mem_eraseSites G M U i e).mpr ⟨hm,
      fun h => away (mem_near.mpr (.inl h)),
      fun h => away (mem_near.mpr (.inr ⟨_,h,adj⟩))⟩,hr⟩
  unfold usage
  refine ⟨sub_nonneg.mpr (sum_le_sum fun i _ => Nat.cast_le.mpr (monotone i)),?_⟩
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i : I, if i ∈ W then (1:ℝ) else 0 := by
      refine sum_le_sum fun i _ => ?_
      split
      · exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast cap i)
      · exact sub_nonpos.mpr (Nat.cast_le.mpr (card_le_card (same i (by assumption))))
    _ = (W.card:ℝ) := by rw [sum_boole,filter_mem_eq_inter,univ_inter]
    _ ≤ (T.card:ℝ) := Nat.cast_le.mpr card_image_le

end MultiTotal.Rounding

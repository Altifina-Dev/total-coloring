import TotalColoring.SlotsMatching
import TotalColoring.Extraction

/-! Ordered nonedges inside high-degree neighborhoods. The density
estimate is on the original vertex set. The matching uses a subtype. -/

namespace MultiTotal.Typed

open Finset TotalColoring.Extraction TotalColoring.LargeCore
open scoped Classical
noncomputable section

variable {V W : Type} (H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableEq W] (L : SimpleGraph W) [DecidableRel L.Adj]

theorem missing_count (S : Finset W) :
    (S.card:ℝ)^2 ≤ (missingPairs L S).card + S.card + ∑ x ∈ S, degreeTo L S x := by
  have row (x : W) : S.card ≤
      (S.filter fun y => x ≠ y ∧ ¬L.Adj x y).card + 1 + (S.filter (L.Adj x)).card := by
    have sub : S ⊆ insert x (S.filter fun y => x ≠ y ∧ ¬L.Adj x y) ∪ S.filter (L.Adj x) := by
      intro y hy
      by_cases eq : y = x
      · exact mem_union_left _ (mem_insert.mpr (.inl eq))
      by_cases h : L.Adj x y
      · exact mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)
      exact mem_union_left _ (mem_insert.mpr (.inr (mem_filter.mpr ⟨hy,Ne.symm eq,h⟩)))
    exact (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _))
  have all := sum_le_sum (s := S) (fun x _ => row x)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at all
  have eq : (missingPairs L S).card =
      ∑ x ∈ S, (S.filter fun y => x ≠ y ∧ ¬L.Adj x y).card := by
    simp only [missingPairs,card_filter,sum_product]
  rw [← eq,← sq] at all
  unfold degreeTo
  exact_mod_cast all

theorem rich (e : W ↪ V) (map : ∀ x y, L.Adj x y → H.Adj (e x) (e y))
    {d : ℕ} {b : ℝ} (bp : 0 < b) (small : b ≤ 1/100) (enough : 4 ≤ b*d)
    (sparse : ∀ U : Finset V, (↑U : Set V) ⊆ Set.range e → U.card ≤ d →
      ∑ x ∈ U, degreeTo H U x ≤ (1-50*b)*d*U.card)
    (S : Finset W) (low : (1-b)*d ≤ (S.card:ℝ)) (high : S.card ≤ d) :
    40*b*d^2 ≤ ((missingPairs L S).card:ℝ) := by
  have inc : (↑(S.image e) : Set V) ⊆ Set.range e := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact ⟨y,rfl⟩
  have size := card_image_of_injective S e.injective
  have bd := sparse (S.image e) inc (size.le.trans high)
  rw [size,sum_image (e.injective.injOn)] at bd
  have row (x : W) : degreeTo L S x ≤ degreeTo H (S.image e) (e x) := by
    unfold degreeTo
    apply Nat.cast_le.mpr
    rw [← card_image_of_injective (S.filter _) e.injective]
    apply card_le_card
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨zs,adj⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_image_of_mem e zs,map _ _ adj⟩
  have upper := (sum_le_sum (s := S) (fun x _ => row x)).trans bd
  have large : (9:ℝ)/10*d ≤ S.card := by
    linarith only [low,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) d),
      Nat.cast_nonneg (α := ℝ) d]
  have u : 48*b*d ≤ (S.card:ℝ)-1-(1-50*b)*d := by linarith only [enough,low]
  have v := mul_le_mul u large (by positivity) (by linarith only [u,show 0 ≤ 48*b*d by positivity])
  linarith only [v,missing_count L S,upper,show 0 ≤ b*d^2 by positivity]

end
end MultiTotal.Typed

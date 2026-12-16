import MultiRounding.Halve

/-! Recover the totals over the paired lists from the layers. -/

namespace MultiTotal.Rounding

open Finset TotalColoring TotalColoring.Round TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [DecidableEq E] {d k p μ : ℕ}

theorem HalfAt.flat (h : HalfAt d p μ) (G : Graph V E) (M N : I → Finset E)
    (X : Finset V) (T : Finset (Finset V)) (W : Finset (Finset E))
    (pos : 0 < k) (hm : ∀ i, G.Matching (M i)) (hn : ∀ i, G.Matching (N i))
    (count : 2 * Fintype.card I ≤ d)
    (entry : ∀ x ∈ X, ∀ y ∈ X, load (tower G M) (tower G N) x y ≤ μ*k)
    (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p)
    (cap : ∀ S ∈ T, (∑ i, losses (G.view (M i)) S) + (∑ i, losses (G.view (N i)) S) ≤ 2000 * d)
    (readers : ∀ x, (W.filter fun R => x ∈ scope G R).card ≤ d ^ p)
    (am : ∀ R ∈ W, ∀ i, (M i ∩ R).card ≤ 1) (an : ∀ R ∈ W, ∀ i, (N i ∩ R).card ≤ 1)
    (small : ∀ S ∈ T, 3 * S.card ≤ d ^ 2) (shortR : ∀ R ∈ W, 3 * (scope G R).card ≤ d ^ 2)
    (singles : ∀ x, {x} ∈ T) :
    ∃ J : I → Finset E, (∀ i, J i ⊆ M i ∪ N i ∧ G.Matching (J i)) ∧
      (∀ S ∈ T, |2 * (∑ i, losses (G.view (J i)) S) - ((∑ i, losses (G.view (M i)) S) +
        ∑ i, losses (G.view (N i)) S)| ≤ 2 * (err d + cost (p+1))) ∧
      (∀ R ∈ W, |2 * usage J R - (usage M R + usage N R)| ≤ 2 * (err d + cost (p+1))) ∧
      ∀ S ⊆ X, 2 * |2 * (∑ i, edges (G.view (J i)) S) - ((∑ i, edges (G.view (M i)) S) +
        ∑ i, edges (G.view (N i)) S)| ≤ (Real.sqrt (2*d) +
          Real.sqrt (S.card * (k * err d)) + 2 * cost (p+1)) * S.card := by
  have loss (K : I → Finset E) (S : Finset V) :
      losses (tower G K) (layers I S) = ∑ i, losses (G.view (K i)) S := by
    rw [layers, layer_losses _ (tower_layered G K)]
    simp only [tower,slice_stack]
  have budget (R) (hr : R ∈ lifted I T) :
      losses (tower G M) R + losses (tower G N) R ≤ 2000 * d := by
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hr
    rw [loss,loss]
    exact cap S hs
  obtain ⟨J, good, miss, used, vol⟩ := h G M N k X T W pos hm hn count entry
    few budget readers am an small shortR singles
  refine ⟨J, good, ?_, used, ?_⟩
  · intro S hs
    simpa only [loss] using miss _ (mem_image_of_mem (layers I) hs)
  · intro S hs
    have q := vol S hs
    simp only [tower, layer_volume, slice_stack, ← mul_sum] at q
    refine le_trans (le_of_eq ?_) q
    conv_lhs => lhs; rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← abs_mul]
    congr 1
    ring

end
end MultiTotal.Rounding

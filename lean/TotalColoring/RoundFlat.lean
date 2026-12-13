import TotalColoring.RoundHalve
import TotalColoring.RoundLayers

/-! Lift each vertex test to all paired copies. Convert the row sums
of adjacency matrices back to ordinary internal edge counts. -/

namespace TotalColoring.Round

open Finset Split
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {d k p : ℕ}

theorem HalfAt.flat (h : HalfAt d p) (A B : I → SimpleGraph V)
    (T : Finset (Finset V)) (pos : 0 < k) (ha : ∀ i, Thin (A i)) (hb : ∀ i, Thin (B i))
    (count : 2 * Fintype.card I ≤ d) (entry : ∀ x y, load (stack A) (stack B) x y ≤ k)
    (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p)
    (cap : ∀ S ∈ T, (∑ i, losses (A i) S) + (∑ i, losses (B i) S) ≤ 2000 * d)
    (small : ∀ S ∈ T, 3 * S.card ≤ d ^ 2) (singles : ∀ x, {x} ∈ T) :
    ∃ M : I → SimpleGraph V, (∀ i, M i ≤ A i ⊔ B i ∧ Thin (M i)) ∧
      (∀ S ∈ T, |2 * (∑ i, losses (M i) S) - ((∑ i, losses (A i) S) +
        ∑ i, losses (B i) S)| ≤ 2 * (err d + cost p)) ∧
      ∀ S : Finset V, 2 * |2 * (∑ i, edges (M i) S) - ((∑ i, edges (A i) S) +
        ∑ i, edges (B i) S)| ≤ (Real.sqrt (2 * d) +
          Real.sqrt (S.card * (k * err d)) + 2 * cost p) * S.card := by
  let lift (S : Finset V) := (univ : Finset I) ×ˢ S
  let U := T.image lift
  have readers (x : I × V) : (U.filter fun S => x ∈ S).card ≤ d ^ p := by
    refine le_trans (card_le_card ?_) (card_image_le.trans (few x.2) :
      ((T.filter fun S => x.2 ∈ S).image lift).card ≤ d ^ p)
    intro R hr
    obtain ⟨hu, hit⟩ := mem_filter.mp hr
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨S, mem_filter.mpr ⟨hs, (mem_product.mp hit).2⟩, rfl⟩
  have size (R) (hr : R ∈ U) : 3 * R.card ≤ d ^ 3 := by
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hr
    rw [show (lift S).card = Fintype.card I * S.card by simp [lift], mul_comm (Fintype.card I),
      ← mul_assoc, show 3 = 2 + 1 by rfl, pow_succ]
    exact Nat.mul_le_mul (small S hs) (by omega)
  have old (R) (hr : R ∈ U) :
      losses (stack A) R + losses (stack B) R ≤ 2000 * d := by
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hr
    unfold lift
    rw [layer_losses _ (stack_layer A), layer_losses _ (stack_layer B)]
    simpa only [slice_stack] using cap S hs
  obtain ⟨M, sub, thin, miss, vol⟩ := h (stack A) (stack B) k U pos (stack_layer _) (stack_layer _)
    (stack_thin _ ha) (stack_thin _ hb) count entry readers old size
    (fun x => mem_image_of_mem lift (singles x))
  have layers : Layered M := by
    intro x y he
    rcases (show (stack A).Adj x y ∨ (stack B).Adj x y from sub he) with e | e <;> exact e.1
  refine ⟨slice M, fun i => ⟨?_, slice_thin M thin i⟩, ?_, ?_⟩
  · intro x y he
    rcases (show (stack A).Adj (i,x) (i,y) ∨ (stack B).Adj (i,x) (i,y) from sub he) with e | e
    · exact Or.inl e.2
    · exact Or.inr e.2
  · intro S hs
    have q := miss _ (mem_image_of_mem lift hs)
    unfold lift at q
    rw [layer_losses M layers, layer_losses _ (stack_layer A), layer_losses _ (stack_layer B)] at q
    simpa only [slice_stack] using q
  · intro S
    have q := vol S
    simp only [layer_volume, slice_stack, ← mul_sum] at q
    refine le_trans (le_of_eq ?_) q
    conv_lhs => lhs; rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← abs_mul]
    congr 1
    ring

end
end TotalColoring.Round

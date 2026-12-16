import MultiType.LargeDensity
import MultiType.LargeLabels

/-! Local assignment on the original vertex set. -/

namespace MultiTotal.Typed

open Finset TotalColoring.Extraction TotalColoring.LargeCore
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq C]
    (H : SimpleGraph V) [DecidableRel H.Adj] {K b a : ℝ} {d : ℕ}

set_option maxHeartbeats 1500000 in
theorem large (S : Finset V) (bad : V → Finset C)
    (card : Fintype.card C = d+2)
    (kp : 1 ≤ K) (bp : 0 < b) (bs : b ≤ 1/100) (big : 100 ≤ d)
    (low : d+2 ≤ S.card) (size : (S.card:ℝ) ≤ K*d)
    (high : 20 ≤ saving K b*d) (grow : K ≤ (saving K b/150)^3*d)
    (sparse : ∀ U : Finset V, U ⊆ S → U.card ≤ d →
      ∑ x ∈ U, degreeTo H U x ≤ (1-50*b)*d*U.card)
    (thin : 4*a ≤ saving K b) (ap : 0 ≤ a)
    (few : ∀ x ∈ S, ((bad x).card:ℝ) ≤ 2*a*d)
    (degree : ∀ x, H.degree x ≤ d) :
    ∃ f : V → C, (∀ x ∈ S, f x ∉ bad x) ∧ (∀ x ∈ S, ∀ y ∈ S, H.Adj x y → f x ≠ f y) ∧
      ∀ c, ((S.filter fun x => f x = c).card:ℝ) ≤ 5*K^3/b := by
  let L : SimpleGraph ↥S := H.comap (Subtype.val : ↥S → V)
  let e : ↥S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have map (x y : ↥S) (h : L.Adj x y) : H.Adj (e x) (e y) := h
  have count : Fintype.card ↥S = S.card := Fintype.card_coe _
  have mx (x : ↥S) : L.degree x ≤ d := by
    have sub : (L.neighborFinset x).image e ⊆ H.neighborFinset (e x) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact (H.mem_neighborFinset _ _).mpr (map x z ((L.mem_neighborFinset _ _).mp hz))
    have step := card_le_card sub
    rw [card_image_of_injective _ e.injective,L.card_neighborFinset_eq_degree,
      H.card_neighborFinset_eq_degree] at step
    exact step.trans (degree _)
  have many (x : ↥S) (h : (1-b)*d ≤ (L.degree x:ℝ)) :
      40*b*d^2 ≤ ((missingPairs L (L.neighborFinset x)).card:ℝ) := by
    have sb : saving K b ≤ b := div_le_self bp.le (one_le_pow₀ kp)
    have enough : 4 ≤ b*d := by
      linarith only [high,mul_le_mul_of_nonneg_right sb (Nat.cast_nonneg (α := ℝ) d)]
    refine rich H L e map bp bs enough ?_ _ ?_ ?_
    · intro U sub
      apply sparse
      intro y hy
      obtain ⟨z,rfl⟩ := sub hy
      exact z.property
    · rwa [L.card_neighborFinset_eq_degree]
    · rw [L.card_neighborFinset_eq_degree]
      exact mx _
  obtain ⟨g,good,valid,uses⟩ := large_labels L (fun x => bad x.val) card kp bp bs big
    (by rwa [count]) (by rwa [count]) high grow many thin ap (fun x => few _ x.property) mx
  have ne : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  let f (x : V) := if hx : x ∈ S then g ⟨x,hx⟩ else Classical.choice ne
  have eq (x) (hx : x ∈ S) : f x = g ⟨x,hx⟩ := by simp [f,hx]
  refine ⟨f,fun x hx => ?_,fun x hx y hy adj => ?_,fun c => ?_⟩
  · rw [eq x hx]
    exact good ⟨x,hx⟩
  · rw [eq x hx,eq y hy]
    exact valid _ _ adj
  · apply le_trans _ (uses c)
    apply Nat.cast_le.mpr
    rw [← card_image_of_injective _ e.injective]
    apply card_le_card
    intro x hx
    obtain ⟨mem,hf⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨⟨x,mem⟩,mem_filter.mpr ⟨mem_univ _,(eq x mem).symm.trans hf⟩,rfl⟩

end
end MultiTotal.Typed

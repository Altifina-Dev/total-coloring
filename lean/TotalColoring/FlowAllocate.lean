import TotalColoring.FlowPathsCut

/-! Scale all paths with the same two endpoints by the same
factor. A zero entry of the original walk receives no mass. -/

namespace TotalColoring.Flow

open Finset
noncomputable section

variable {X Y : Type*} [Fintype Y]

open scoped Classical

variable {W : Type*} [Fintype W]

structure Allocated (S : Finset X) (w p : X → Y → W → ℝ) (u : ℝ) : Prop where
  nn : ∀ x y r, 0 ≤ p x y r
  bound : ∀ x y r, p x y r ≤ 2 * w x y r
  off : ∀ x ∉ S, ∀ y r, p x y r = 0
  row : ∀ x ∈ S, ∑ y, ∑ r, p x y r = 1
  col : ∀ y, ∑ x ∈ S, ∑ r, p x y r ≤ u

theorem distribute {S : Finset X} {w : X → Y → W → ℝ} {u : ℝ}
    (up : 0 ≤ u) (pos : ∀ x y r, 0 ≤ w x y r) (mass : ∀ x ∈ S, 3/4 ≤ ∑ y, ∑ r, w x y r)
    (spread : ∀ T ⊆ S, ∀ Z : Finset Y, Z.card * u ≤ (T.card : ℝ) →
      ∑ x ∈ T, ∑ y ∈ Z, ∑ r, w x y r ≤ T.card / (16:ℝ)) :
    ∃ p, Allocated S w p u := by
  let a (x : S) (y : Y) := ∑ r, w x.val y r
  have nn (x : S) (y : Y) : 0 ≤ a x y := sum_nonneg fun r _ => pos _ _ r
  have bound (T : Finset S) (Z : Finset Y) (small : Z.card * u ≤ (T.card : ℝ)) :
      ∑ x ∈ T, ∑ y ∈ Z, a x y ≤ T.card / (16:ℝ) := by
    have sub : T.map (Function.Embedding.subtype (· ∈ S)) ⊆ S := by
      intro i hi
      obtain ⟨x, _, rfl⟩ := mem_map.mp hi
      exact x.property
    have h := spread _ sub Z (by rwa [card_map])
    rw [card_map, sum_map] at h
    exact h
  obtain ⟨f,hf,cap⟩ := solve (fun x y => mul_nonneg (by norm_num) (nn x y))
    (paths_cut up nn (fun x => mass x.val x.property) bound)
  let t (x : S) (y : Y) := f x y / a x y
  have tn (x : S) (y : Y) : 0 ≤ t x y := div_nonneg (hf.1.1 x y) (nn x y)
  have th (x : S) (y : Y) : f x y ≤ 2 * a x y := hf.1.2 x y
  have tl (x : S) (y : Y) : t x y ≤ 2 := by
    rcases (nn x y).eq_or_lt with h|h
    · simp [t,← h]
    exact (div_le_iff₀ h).mpr (th x y)
  let p (x : X) (y : Y) (r : W) := if h : x ∈ S then t ⟨x,h⟩ y * w x y r else 0
  have eq (x : S) (y : Y) : ∑ r, p x.val y r = f x y := by
    simp only [p, dite_eq_left x.property, ← mul_sum]
    change f x y / a x y * a x y = f x y
    rcases (nn x y).eq_or_lt with h|h
    · have h0 : 0 ≤ f x y := hf.1.1 x y
      rw [← h, mul_zero]
      linarith only [th x y,h0,h]
    exact div_mul_cancel₀ _ h.ne'
  refine ⟨p,?_,?_,?_,?_,?_⟩
  · intro x y r
    by_cases h : x ∈ S
    · simp only [p, dite_eq_left h]
      exact mul_nonneg (tn ⟨x,h⟩ y) (pos x y r)
    simp [p,h]
  · intro x y r
    by_cases h : x ∈ S
    · simp only [p,dite_eq_left h]
      exact mul_le_mul_of_nonneg_right (tl ⟨x,h⟩ y) (pos x y r)
    simpa [p,h] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pos x y r)
  · intro x hx y r
    simp [p,hx]
  · intro x hx
    exact (sum_congr rfl fun y _ => eq ⟨x,hx⟩ y).trans (hf.2 ⟨x,hx⟩)
  · intro y
    rw [← sum_attach S (fun x => ∑ r, p x y r)]
    exact (sum_congr rfl fun x _ => eq x y).trans_le (cap y)

end
end TotalColoring.Flow

import TotalColoring.LateDivision
import TotalColoring.LateBatches
import TotalColoring.LateChoice

/-! The last (k+1)^3 divisions. Spend k+1 levels on each batch of
slots, then choose one of the two remaining colors at each vertex. -/

namespace TotalColoring.LateChoice

open Finset
open scoped Classical
noncomputable section

variable {X Ω : Type} [Fintype X] [DecidableEq X] {k : ℕ}
    {N : Ω → X → Finset X} {valid : ℕ → Ω → Prop}

private theorem batch_eq {i a b k : ℕ} (a₁ : a * (k + 1) ≤ i)
    (a₂ : i < a * (k + 1) + k) (b₁ : b * (k + 1) ≤ i)
    (b₂ : i < b * (k + 1) + k) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have := Nat.mul_le_mul_right (k + 1) h
    rw [Nat.succ_mul] at this
    omega
  · exact h
  · have := Nat.mul_le_mul_right (k + 1) h
    rw [Nat.succ_mul] at this
    omega

theorem Division.finish (D : Division N valid ((k + 1) ^ 3)) (s : Ω)
    (init : valid 0 s) (J : SimpleGraph X) [DecidableRel J.Adj]
    (incl : ∀ x, N s x ⊆ J.neighborFinset x) (deg : ∀ x, J.degree x ≤ k) :
    ∃ t, valid ((k + 1) ^ 3) t ∧ ∀ x, (N t x).card ≤ 1 := by
  obtain ⟨f, sep⟩ := batches J deg
  let start (x : X) := (f x).val * (k + 1)
  let Y (i : ℕ) := univ.filter fun x => start x ≤ i ∧ i < start x + k
  refine D.iterate s init (fun x hx => J.notMem_neighborFinset_self x (incl x hx))
    Y ?_ k ?_ start (fun _ _ h₁ h₂ => mem_filter.mpr ⟨mem_univ _, h₁, h₂⟩) ?_
  · intro i _ x hx y hy ne
    obtain ⟨_, a₁, a₂⟩ := mem_filter.mp hx
    obtain ⟨_, b₁, b₂⟩ := mem_filter.mp hy
    exact (sep x y ne (Fin.ext (batch_eq a₁ a₂ b₁ b₂))).mono
      (insert_subset_insert _ (incl x)) (insert_subset_insert _ (incl y))
  · intro x
    exact (card_le_card (incl x)).trans ((J.card_neighborFinset_eq_degree x).trans_le (deg x))
  · intro x
    have := Nat.mul_le_mul_right (k + 1) (f x).isLt
    rw [Nat.succ_mul, ← pow_succ] at this
    change (f x).val * (k + 1) + (k + 1) ≤ (k + 1) ^ 3 at this
    unfold start
    omega

variable {V C : Type} [DecidableEq V] (J : SimpleGraph V) (Y : Finset V)

theorem final_choice {U : Ω → (↥Y × Fin 2) → Finset (↥Y × Fin 2)}
    (D : Division U valid ((k + 1) ^ 3)) (s : Ω) (init : valid 0 s)
    (H : SimpleGraph (↥Y × Fin 2)) [DecidableRel H.Adj]
    (incl : ∀ x, U s x ⊆ H.neighborFinset x) (deg : ∀ x, H.degree x ≤ k)
    (color : Ω → ↥Y × Fin 2 → C)
    (cover : ∀ t, valid ((k + 1) ^ 3) t → ∀ x y, conflict J Y (color t) x y → y ∈ U t x) :
    ∃ t, valid ((k + 1) ^ 3) t ∧ ∃ pick : ↥Y → Fin 2, ∀ x y : ↥Y,
      J.Adj x.val y.val → color t (x, pick x) ≠ color t (y, pick y) := by
  obtain ⟨t, ht, small⟩ := D.finish s init H incl deg
  refine ⟨t, ht, choose_slots J Y (color t) ?_⟩
  exact fun x => (card_le_card (fun y hy => cover t ht x y (mem_filter.mp hy).2)).trans (small x)

end
end TotalColoring.LateChoice

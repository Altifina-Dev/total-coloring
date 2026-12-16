import MultiBalance.Distribute

/-! Only weights on the live vertices enter the hypothesis.
All other weights are ignored. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {G : Graph V E} {r d : ℕ}

structure WeightTest (U : Finset V) (w : V → V → ℝ) (m : V → ℕ) (d : ℕ) : Prop where
  sym : ∀ x ∈ U, ∀ y ∈ U, w x y = w y x
  valid : ∀ x ∈ U, ∀ y ∈ U, 0 ≤ w x y ∧ w x y ≤ 1
  rows : ∀ x ∈ U, 0 < m x → (∑ y ∈ U, (m y : ℝ) * w x y) ≤ d

theorem Painting.regional [Fintype V] [Fintype E] (A : G.Painting (Fin r))
    (F : PairedParts V) (U : Finset V) (w : V → V → ℝ) (T : Finset (Finset V))
    (out : ∀ x ∈ U, ∀ S ∈ F.blocks, x ∉ S)
    (hd : 1 ≤ d) (half : d ≤ 2*r) (sub : ∀ S ∈ T, S ⊆ U)
    (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d+1)
    (extra : ∀ S ∈ T, (∑ x ∈ S, (A.freeCount x : ℝ)) * (1 / (d:ℝ)^((1:ℝ)/3)) ≤ 3*d)
    {m : V → ℕ} (same : ∀ x ∈ U, A.freeCount x = m x) (weight : WeightTest U w m d) :
    ∃ B : G.Painting (Fin r), F.Balanced B ∧ B.Distributed U w T d := by
  let z (x y : V) := if x ∈ U ∧ y ∈ U then w x y else 0
  have sym (x y) : z x y = z y x := by
    by_cases h : x ∈ U ∧ y ∈ U
    · simp only [z,ite_eq_left h,ite_eq_left h.symm,weight.sym x h.1 y h.2]
    · have h' : ¬ (y ∈ U ∧ x ∈ U) := fun h' => h h'.symm
      simp only [z,ite_eq_right h,ite_eq_right h']
  have valid (x y) : 0 ≤ z x y ∧ z x y ≤ 1 := by
    unfold z
    split
    next h => exact weight.valid x h.1 y h.2
    next => exact ⟨le_rfl,zero_le_one⟩
  have rows (x) (hx : x ∈ U) (pos : 0 < A.freeCount x) :
      ∑ y ∈ U, (A.freeCount y : ℝ) * z x y ≤ d := by
    rw [same x hx] at pos
    refine le_trans (le_of_eq ?_) (weight.rows x hx pos)
    refine sum_congr rfl fun y hy => ?_
    rw [same y hy,show z x y = w x y from ite_eq_left ⟨hx,hy⟩]
  obtain ⟨B,_,good,dist⟩ := A.distribute F U z T out hd half sub few extra sym valid rows
  refine ⟨B,good,?_,dist.size⟩
  intro i x hx hm
  refine le_trans (le_of_eq ?_) (dist.rows i x hx hm)
  exact sum_congr rfl fun y hy => (show z x y = w x y from ite_eq_left ⟨hx,(mem_filter.mp hy).1⟩).symm

end
end MultiTotal.Graph

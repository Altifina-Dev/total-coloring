import TotalColoring.LateFinal
import TotalColoring.LateSparse

/-! A leaf of the late division contains one color. The allowed
states can retain any additional boundary and contact invariant. -/

namespace TotalColoring.LateChoice

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V Z C Ω : Type} [DecidableEq V] (J : SimpleGraph V) (Y : Finset V)
    {G : SimpleGraph Z} (e : V → Z) (target : Classes G C → Prop)

structure Endgame (Ω : Type) (k : ℕ) where
  valid : ℕ → Ω → Prop
  N : Ω → (↥Y × Fin 2) → Finset (↥Y × Fin 2)
  start : Ω
  init : valid 0 start
  H : SimpleGraph (↥Y × Fin 2)
  dec : DecidableRel H.Adj
  incl : letI := dec
         ∀ x, N start x ⊆ H.neighborFinset x
  degree : letI := dec
           ∀ x, H.degree x ≤ k
  divide : Division N valid ((k + 1) ^ 3)
  result : ∀ t, valid ((k + 1) ^ 3) t →
    ∃ (A : Classes G C) (color : ↥Y × Fin 2 → C), target A ∧
      (∀ x : Y, ∀ c, A.free c (e x.val) → ∃ i, color (x, i) = c) ∧
      ∀ x y, conflict J Y color x y → y ∈ N t x

theorem Endgame.finish {k : ℕ} (plan : Endgame J Y e target Ω k) :
    ∃ A : Classes G C, target A ∧ ∀ x ∈ Y, ∀ c, A.free c (e x) →
      (Y.filter fun y => J.Adj x y ∧ A.free c (e y)).card ≤ 1 := by
  let _ := plan.dec
  obtain ⟨t, valid, low⟩ :=
    plan.divide.finish plan.start plan.init plan.H plan.incl plan.degree
  obtain ⟨A, color, ready, slots, cover⟩ := plan.result t valid
  refine ⟨A, ready, sparse_of_slots J Y A e color slots ?_⟩
  intro x
  exact (card_le_card fun y hy => cover x y (mem_filter.mp hy).2).trans (low x)

end
end TotalColoring.LateChoice

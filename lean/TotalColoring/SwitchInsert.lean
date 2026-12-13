import TotalColoring.SwitchVisit
import TotalColoring.SwitchJump

/-! A selected actual jump was free after the previous transfers.
Across all the selections it belongs to a single path. -/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {n : ℕ} {T τ : ℝ} {D : System C S n T τ}
    {H : Transfers V C} {A : Classes G C} {K : Trial V C n → Prop}
    (F : D.Pack H K) (R : D.Realization H A)

include F

theorem Pack.jump_path {p q : Trial V C n} (hp : K p) (hq : K q) {x y : V}
    (a : Jump p x y) (b : Jump q x y) : p = q := by
  by_contra ne
  obtain ⟨i, hi⟩ := a
  obtain ⟨j, hj⟩ := b
  exact (F.separate p q hp hq (Ne.symm ne)).2 (p.2.2.2.2 i) (mem_image_of_mem _
    (mem_univ i)) j (shared_edge hi hj)

include R

theorem Pack.actual_jump {p : Trial V C n} (hp : K p) {x y : V} (a : Jump p x y) :
    (x ∉ S ∧ y ∉ S ∧ ¬G.Adj x y) ∨ (G.Adj x y ∧ ∀ c, ¬A.edge c x y) := by
  obtain ⟨i, hi⟩ := a
  have pos := D.jump_positive (F.allowed p hp).2 i
  rcases R.jump p.1 _ _ pos with h | ⟨adj, old | ⟨e, he, same⟩⟩
  · rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl h
    · exact .inl ⟨h.2.1, h.1, fun a => h.2.2 a.symm⟩
  · rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr ⟨adj, old⟩
    · exact .inr ⟨adj.symm, fun c a => old c (A.symm a)⟩
  · exact ((F.allowed p hp).1.2.2.2 e he i same).elim

end
end TotalColoring.Oriented.System

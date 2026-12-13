import TotalColoring.SwitchClasses
import TotalColoring.SwitchSteps

/-! No matching edge leaves the vertices visited in its color.
At a real site the matching step is always an actual edge. -/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {n : ℕ} {T τ : ℝ} {D : System C S n T τ}
    {H : Transfers V C} {A : Classes G C} {K : Trial V C n → Prop}
    (F : D.Pack H K) (R : D.Realization H A)

include F R

theorem Pack.mate {p : Trial V C n} (hp : K p) {x : V} (hx : x ∈ visits p) :
    (∃ y ∈ visits p, A.edge p.1 x y) ∨ (x ∉ S ∧ A.free p.1 x) := by
  obtain ⟨y, hy, h | h⟩ := D.paired_visit (F.allowed p hp).2 hx
  · rcases R.matching p.1 x y (F.untouched hp hx) (F.untouched hp hy) h with a | b
    · exact .inl ⟨y, hy, a⟩
    · exact .inr ⟨b.1, b.2.2.1⟩
  · rcases R.matching p.1 y x (F.untouched hp hy) (F.untouched hp hx) h with a | b
    · exact .inl ⟨y, hy, A.symm a⟩
    · exact .inr ⟨b.2.1, b.2.2.2⟩

theorem Pack.closed {c : C} {x y : V} (hx : changed K c x) (h : A.edge c x y) :
    changed K c y := by
  obtain ⟨p, hp, rfl, hx⟩ := hx
  rcases F.mate R hp hx with ⟨z, hz, hz'⟩ | ⟨_, free⟩
  · exact ⟨p, hp, rfl, A.unique hz' h ▸ hz⟩
  · exact (free y h).elim

theorem Pack.occupied {c : C} {x : V} (hx : changed K c x) (real : x ∈ S) :
    ¬A.free c x := by
  obtain ⟨p, hp, rfl, hx⟩ := hx
  rcases F.mate R hp hx with ⟨z, _, edge⟩ | ⟨out, _⟩
  · exact fun free => free z edge
  · exact (out real).elim

end
end TotalColoring.Oriented.System

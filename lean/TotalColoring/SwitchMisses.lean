import TotalColoring.SwitchMatching

/-! On real sites, a color misses exactly the old free vertices
and its newly selected endpoints. The two sets are disjoint. -/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {n : ℕ} {T τ : ℝ} {D : System C S n T τ}
    {H : Transfers V C} {A : Classes G C} {K : Trial V C n → Prop}
    (F : D.Pack H K) (R : D.Realization H A)

theorem Pack.misses_path {p : Trial V C n} (hp : K p) {x : V} (hx : x ∈ visits p)
    (real : x ∈ S) :
    (F.switched R).free p.1 x ↔ RealEnd S p x := by
  have pos := (F.allowed p hp).2
  constructor
  · intro free
    refine ⟨real, ?_⟩
    by_contra miss
    obtain ⟨y, jump⟩ := (D.jump_iff pos x).mpr ⟨hx, not_or.mp miss⟩
    obtain h | h := F.actual_jump R hp jump
    · exact h.1 real
    · exact free y (.inr ⟨h.1, p, hp, rfl, jump⟩)
  · rintro ⟨_, e⟩ y (⟨_, off, _⟩ | ⟨_, q, hq, hc, j⟩)
    · exact off ⟨p, hp, rfl, hx⟩
    · have eq := F.same hq hp hc j.visited hx
      subst q
      exact not_or.mpr ((D.jump_iff pos x).mp ⟨y, j⟩).2 e

theorem Pack.misses {c : C} {x : V} (real : x ∈ S) :
    (F.switched R).free c x ↔
      A.free c x ∨ (∃ p, K p ∧ p.1 = c ∧ RealEnd S p x) := by
  constructor
  · intro free
    by_cases h : changed K c x
    · obtain ⟨p, hp, rfl, hx⟩ := h
      exact .inr ⟨p, hp, rfl, (F.misses_path R hp hx real).mp free⟩
    · exact .inl ((F.free_off R h).mp free)
  · rintro (free | ⟨p, hp, rfl, h⟩)
    · exact (F.free_off R (fun hit => F.occupied R hit real free)).mpr free
    · have he := D.ends_visit (F.allowed p hp).2
      have hv : x ∈ visits p := by rcases h.2 with rfl | rfl; exact he.1; exact he.2
      exact (F.misses_path R hp hv real).mpr h

include F in
theorem Pack.permitted {p : Trial V C n} (hp : K p) {x : V} (he : RealEnd S p x) :
    x ∉ H.ends p.1 := by
  have h := (F.allowed p hp).1
  rcases he.2 with rfl | rfl
  · exact h.1
  · exact h.2.1

end
end TotalColoring.Oriented.System

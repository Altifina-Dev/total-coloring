import TotalColoring.Sequence
import TotalColoring.KempeTotals

/-! Transfer the matching classes and the exterior vertex colors to the original
graph. The other edges and vertices are left blank for the later stages. -/

namespace TotalColoring.Oriented.System

open SimpleGraph
open scoped Classical

variable {V C : Type} {G K : SimpleGraph V} {d : ℕ}

theorem Classes.to_paint (M : Classes K C) (sub : K ≤ G) (full : M.covers)
    (X : Finset V) (f : ↥X → C) (proper : ∀ x y, G.Adj x.val y.val → f x ≠ f y)
    (free : ∀ x, M.free (f x) x.val) (r : C ≃ Fin (d + 2)) :
    ∃ B : Paint G d,
      (∀ x c, B.vertex x = some (r c) ↔ ∃ hx : x ∈ X, f ⟨x, hx⟩ = c) ∧
      (∀ (e : G.edgeSet) x y, e.val = s(x, y) → (B.edge e = none ↔ ¬K.Adj x y)) ∧
      (∀ (e : G.edgeSet) x y, e.val = s(x, y) → ∀ c, B.edge e = some (r c) ↔ M.edge c x y) := by
  let vertex (x : V) := if hx : x ∈ X then some (r (f ⟨x, hx⟩)) else none
  have v_spec (x : V) (c : C) :
      vertex x = some (r c) ↔ ∃ hx : x ∈ X, f ⟨x, hx⟩ = c := by
    by_cases h : x ∈ X <;> simp [vertex, h]
  let hit (e : G.edgeSet) (c : C) : Prop :=
    ∃ (x y : V) (h : M.edge c x y), e = (⟨s(x, y), sub (M.sub h)⟩ : G.edgeSet)
  have hits (e : G.edgeSet) (x y : V) (eq : e.val = s(x, y)) (c : C) :
      hit e c ↔ M.edge c x y := by
    constructor
    · rintro ⟨u, v, h, he⟩
      have pair : s(x, y) = s(u, v) := eq.symm.trans (congrArg Subtype.val he)
      rcases Sym2.eq_iff.mp pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact M.symm h
    · exact fun h => ⟨x, y, h, Subtype.ext eq⟩
  let edge (e : G.edgeSet) := if h : ∃ c, hit e c then some (r h.choose) else none
  have e_spec (e : G.edgeSet) (x y : V) (eq : e.val = s(x, y)) (c : C) :
      edge e = some (r c) ↔ M.edge c x y := by
    by_cases h : ∃ c, hit e c
    · have h₀ := (hits e x y eq _).mp h.choose_spec
      simp only [edge, dite_eq_left h, Option.some.injEq, r.injective.eq_iff]
      exact ⟨fun hc => hc ▸ h₀, fun hc => M.color h₀ hc⟩
    · have no : ¬M.edge c x y := fun hc => h ⟨c, (hits e x y eq c).mpr hc⟩
      simp [edge, h, no]
  have blank (e : G.edgeSet) (x y : V) (eq : e.val = s(x, y)) :
      edge e = none ↔ ¬K.Adj x y := by
    constructor
    · intro he h
      obtain ⟨c, hc⟩ := full x y h
      have colored := (e_spec e x y eq c).mpr hc
      rw [he] at colored
      contradiction
    · intro h
      have no : ¬∃ c, hit e c := fun ⟨c, hc⟩ => h (M.sub ((hits e x y eq c).mp hc))
      exact dite_eq_right no
  refine ⟨⟨vertex, edge, ?_, ?_, ?_⟩, v_spec, blank, e_spec⟩
  · intro e e' x k hx hx' he he'
    obtain ⟨c, rfl⟩ := r.surjective k
    obtain ⟨y, ey⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨z, ez⟩ := Sym2.mem_iff_exists.mp hx'
    have eq := M.unique ((e_spec e x y ey c).mp he) ((e_spec e' x z ez c).mp he')
    subst z
    exact Subtype.ext (ey.trans ez.symm)
  · intro x y k adj hx hy
    obtain ⟨c, rfl⟩ := r.surjective k
    obtain ⟨px, vx⟩ := (v_spec x c).mp hx
    obtain ⟨py, vy⟩ := (v_spec y c).mp hy
    exact proper ⟨x, px⟩ ⟨y, py⟩ adj (vx.trans vy.symm)
  · intro x e k hx hv he
    obtain ⟨c, rfl⟩ := r.surjective k
    obtain ⟨px, vx⟩ := (v_spec x c).mp hv
    obtain ⟨y, ey⟩ := Sym2.mem_iff_exists.mp hx
    have avoid := free ⟨x, px⟩ y
    rw [vx] at avoid
    exact avoid ((e_spec e x y ey c).mp he)

end TotalColoring.Oriented.System

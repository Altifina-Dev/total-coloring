import MultiGrouped.PlanSites

/-! Orient every reserved edge from the high vertex to a
representative of its chosen shore. All copies of such edges
are included in that vertex's bag. -/

namespace MultiTotal.Division.Sites

open Finset
open scoped Classical

variable {V E J : Type} {p : ℕ} (S : Sites V J) (G : Graph V E)
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem reserve_plan (lab : V → E → Fin p → Bool) (W : Finset V)
    (sub : W ⊆ S.exterior) (home : ↥W → J) (shore : ↥W → Bool) :
    ∃ P : Plan G J p,
      P.W = W ∧ P.X ∪ P.W = univ.filter (fun x => S.ix x = none) ∧
      P.lab = lab ∧ (∀ e, P.realEdge e) ∧
      (∀ x, x ∉ P.W → P.cell x = S.ix x) ∧
      (∀ x, x ∉ P.W → P.side x = S.side x) ∧
      (∀ x : ↥W, P.cell x.val = some (home x)) ∧
      ∀ x : ↥W, S.loads G x.val (home x) (shore x) ≤ (P.bag univ x.val).card := by
  let X := univ.filter fun x => S.ix x = none ∧ x ∉ W
  let cell (x : V) := if h : x ∈ W then some (home ⟨x,h⟩) else S.ix x
  let side (x : V) := if h : x ∈ W then shore ⟨x,h⟩ else S.side x
  let u (e : E) := if G.a e ∈ W then G.a e else G.b e
  let v (e : E) := G.other (u e) e
  let R := univ.filter fun e => u e ∈ W ∧ v e ∉ X ∧ v e ∉ W ∧
    cell (u e) = cell (v e) ∧ side (u e) = side (v e)
  have joined (e : E) : G.Joins e (u e) (v e) := by
    by_cases h : G.a e ∈ W <;> simp [Graph.Joins, v, u, Graph.other, h, G.ne e]
  have sep : Disjoint X W := disjoint_left.mpr fun _ h => (mem_filter.mp h).2.2
  have cells (x : V) : cell x = none ↔ x ∈ X := by
    by_cases h : x ∈ W <;> simp [cell, X, h]
  let P : Plan G J p := {
    X := X
    W := W
    sep := sep
    cell := cell
    cells := cells
    side := side
    realEdge := fun _ => True
    lab := lab
    R := R
    u := u
    v := v
    reserve := by
      intro e he
      obtain ⟨_, a, b, c, d, f⟩ := mem_filter.mp he
      exact ⟨joined e, a, b, c, d, f, trivial⟩ }
  refine ⟨P, rfl, ?_, rfl, fun _ => trivial, ?_, ?_, ?_, ?_⟩
  · change X ∪ W = _
    ext x
    by_cases h : x ∈ W
    · simp [h, S.out x (sub h)]
    · simp [h, X]
  · intro x hx
    exact dite_eq_right (show x ∉ W from hx)
  · intro x hx
    exact dite_eq_right (show x ∉ W from hx)
  · intro x
    change cell x.val = _
    simp [cell, x.property]
  intro x
  apply card_le_card
  intro e he
  obtain ⟨hit, hs⟩ := mem_filter.mp he
  obtain ⟨star, hi⟩ := mem_filter.mp hit
  have outside : G.other x.val e ∉ W := by
    intro hy
    exact Option.some_ne_none _ (hi.symm.trans (S.out _ (sub hy)))
  have ux : u e = x.val := by
    rcases (G.mem_star.mp star).2 with a | b
    · simp [u, a, x.property]
    · have a : G.a e ≠ x.val := fun h => G.ne e (h.trans b.symm)
      simp only [Graph.other, a, ite_false] at outside
      simp [u, outside, b]
  have vx : v e = G.other x.val e := by rw [show v e = G.other (u e) e from rfl, ux]
  have away : G.other x.val e ∉ X := by
    intro hy
    exact Option.some_ne_none _ (hi.symm.trans (mem_filter.mp hy).2.1)
  change e ∈ Factor.row u (univ ∩ R) x.val
  simp only [Factor.row, R, mem_filter, mem_inter, mem_univ, true_and, vx, ux,
    and_true]
  exact ⟨x.property, away, outside,
    by simp [cell, outside, x.property, hi], by simp [side, outside, x.property, hs]⟩

end MultiTotal.Division.Sites

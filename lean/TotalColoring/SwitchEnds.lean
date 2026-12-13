import TotalColoring.ScreenOutcome

/-! Real endpoints of retained paths in one run. A shared endpoint
conflicts across all colours. Equal colours also conflict across
closed neighbourhoods, and the menu excludes such pairs within a path. -/

namespace TotalColoring.Oriented.System

open Finset Selection

def RealEnd {V C : Type} {n : ℕ} (S : Finset V) (p : Trial V C n) (x : V) : Prop :=
  x ∈ S ∧ (x = p.2.1 ∨ x = p.2.2.1)

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)
    (T : (D.menu h).Parameters R) {p q : Trial V C n} {x y : V}

theorem realEnd_mem (hx : RealEnd S p x) :
    Sum.inl x ∈ (D.processData h T).graph.ends p ∧ Sum.inl x ∈ (D.processData h T).real := by
  refine ⟨?_, mem_map.mpr ⟨x, hx.1, rfl⟩⟩
  change Sum.inl x ∈ ({first p, last S p} : Finset (Site V C n))
  rcases hx with ⟨hx, rfl | rfl⟩
  · exact mem_insert_self _ _
  · simp [last, hx]

/-- For two distinct real ends of one path, the excluded pairs have zero weight. -/
theorem realEnd_same (pos : 0 < (D.processData h T).weight p)
    (hx : RealEnd S p x) (hy : RealEnd S p y) (ne : x ≠ y) :
    Sum.inl y ∉ (D.processData h T).graph.closed (Sum.inl x) := by
  let M := D.menu h
  have outside : M.b p ∉ M.graph.closed (M.a p) := by
    intro hadj
    have zero : M.weight p = 0 := ite_eq_left hadj
    exact pos.ne' zero
  have hx' : Sum.inl x ∈ M.graph.ends p := (D.realEnd_mem h T hx).1
  have hy' : Sum.inl y ∈ M.graph.ends p := (D.realEnd_mem h T hy).1
  rw [M.ends, mem_insert, mem_singleton] at hx' hy'
  change Sum.inl y ∉ M.graph.closed (Sum.inl x)
  rcases hx' with xa | xb <;> rcases hy' with ya | yb
  · exact (ne (Sum.inl.inj (xa.trans ya.symm))).elim
  · rwa [xa, yb]
  · rw [xb, ya]
    exact fun hadj => outside (M.closed_symm hadj)
  · exact (ne (Sum.inl.inj (xb.trans yb.symm))).elim

variable (K : Trial V C n → Prop) (z : Run (Trial V C n) R)
    (selected : ∀ p, K p → (D.processData h T).schedule.selected R z p)

include selected

theorem realEnd_unique (hp : K p) (hq : K q) (hx : RealEnd S p x) (hy : RealEnd S q x) :
    p = q := by
  let W := D.processData h T
  by_contra ne
  obtain ⟨xp, xr⟩ := D.realEnd_mem h T hx
  have test : q ∈ W.process.tests.tested p := (W.graph.mem_tested W.real).mpr
    ⟨Sum.inl x, xp, xr, Or.inl (D.realEnd_mem h T hy).1⟩
  exact W.process.tests.no_conflicts R R z p q ne test ⟨selected p hp, selected q hq⟩

theorem realEnd_separate (hp : K p) (hq : K q) (ne : p ≠ q) (col : p.1 = q.1)
    (hx : RealEnd S p x) (hy : RealEnd S q y) :
    Sum.inl y ∉ (D.processData h T).graph.closed (Sum.inl x) := by
  let W := D.processData h T
  intro adj
  obtain ⟨xp, xr⟩ := D.realEnd_mem h T hx
  have test : q ∈ W.process.tests.tested p := (W.graph.mem_tested W.real).mpr
    ⟨Sum.inl x, xp, xr, Or.inr ⟨col.symm, Sum.inl y, adj, (D.realEnd_mem h T hy).1⟩⟩
  exact W.process.tests.no_conflicts R R z p q ne test ⟨selected p hp, selected q hq⟩

theorem realEnd_apart (hp : K p) (hq : K q) (pos : 0 < (D.processData h T).weight p)
    (col : p.1 = q.1) (hx : RealEnd S p x) (hy : RealEnd S q y) (ne : x ≠ y) :
    Sum.inl y ∉ (D.processData h T).graph.closed (Sum.inl x) := by
  by_cases eq : p = q
  · subst q
    exact D.realEnd_same h T pos hx hy ne
  · exact D.realEnd_separate h T K z selected hp hq eq col hx hy

end TotalColoring.Oriented.System

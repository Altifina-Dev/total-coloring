import MultiSelected.Guard

/-! The selected ends and the old misses predict a partial coloring of
the live sites. Only incidence in the path experiment is used here.
In particular, different early colors may occupy parallel edge names. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

def predicted {V C : Type} {n : ℕ} (S : Finset V) (old : C → V → Prop)
    (K : Trial V C n → Prop) (c : C) (x : V) : Prop :=
  old c x ∨ ∃ p, K p ∧ c = p.1 ∧ RealEnd S p x

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Multilink G X A j w θ B)
    (T : (D.multiMenu h).Parameters R) {p q : Trial V C n} {x y : V}

theorem multi_realEnd_mem (hx : RealEnd S p x) :
    Sum.inl x ∈ (D.multiProcess h T).graph.ends p ∧ Sum.inl x ∈ (D.multiProcess h T).real := by
  refine ⟨?_, mem_map.mpr ⟨x, hx.1, rfl⟩⟩
  change Sum.inl x ∈ ({first p, last S p} : Finset (Site V C n))
  rcases hx with ⟨hx, rfl | rfl⟩
  · exact mem_insert_self _ _
  · simp [last, hx]

theorem multi_realEnd_same (pos : 0 < (D.multiProcess h T).weight p)
    (hx : RealEnd S p x) (hy : RealEnd S p y) (ne : x ≠ y) :
    Sum.inl y ∉ (D.multiProcess h T).graph.closed (Sum.inl x) := by
  let M := D.multiMenu h
  have outside : M.b p ∉ M.graph.closed (M.a p) := by
    intro adj
    have zero : M.weight p = 0 := ite_eq_left adj
    exact pos.ne' zero
  have hx' : Sum.inl x ∈ M.graph.ends p := (D.multi_realEnd_mem h T hx).1
  have hy' : Sum.inl y ∈ M.graph.ends p := (D.multi_realEnd_mem h T hy).1
  rw [M.ends, mem_insert, mem_singleton] at hx' hy'
  change Sum.inl y ∉ M.graph.closed (Sum.inl x)
  rcases hx' with xa | xb <;> rcases hy' with ya | yb
  · exact (ne (Sum.inl.inj (xa.trans ya.symm))).elim
  · rwa [xa, yb]
  · rw [xb, ya]
    exact fun adj => outside (M.closed_symm adj)
  · exact (ne (Sum.inl.inj (xb.trans yb.symm))).elim

section Selection

variable (K : Trial V C n → Prop) (z : Run (Trial V C n) R)
    (sel : ∀ p, K p → (D.multiProcess h T).schedule.selected R z p)
include sel

theorem multi_realEnd_unique (hp : K p) (hq : K q) (hx : RealEnd S p x) (hy : RealEnd S q x) :
    p = q := by
  let W := D.multiProcess h T
  by_contra ne
  obtain ⟨xp,xr⟩ := D.multi_realEnd_mem h T hx
  have test : q ∈ W.process.tests.tested p := (W.graph.mem_tested W.real).mpr
    ⟨Sum.inl x, xp, xr, Or.inl (D.multi_realEnd_mem h T hy).1⟩
  exact W.process.tests.no_conflicts R R z p q ne test ⟨sel p hp, sel q hq⟩

theorem multi_realEnd_apart (hp : K p) (hq : K q) (pos : 0 < (D.multiProcess h T).weight p)
    (col : p.1 = q.1) (hx : RealEnd S p x) (hy : RealEnd S q y) (ne : x ≠ y) :
    Sum.inl y ∉ (D.multiProcess h T).graph.closed (Sum.inl x) := by
  by_cases eq : p = q
  · subst q
    exact D.multi_realEnd_same h T pos hx hy ne
  let W := D.multiProcess h T
  intro adj
  obtain ⟨xp,xr⟩ := D.multi_realEnd_mem h T hx
  have test : q ∈ W.process.tests.tested p := (W.graph.mem_tested W.real).mpr
    ⟨Sum.inl x, xp, xr, Or.inr ⟨col.symm, Sum.inl y, adj, (D.multi_realEnd_mem h T hy).1⟩⟩
  exact W.process.tests.no_conflicts R R z p q eq test ⟨sel p hp, sel q hq⟩

end Selection

structure MultiSeparated (old : C → V → Prop) : Prop where
  unique : ∀ x ∈ S, ∀ c e, old c x → old e x → c = e
  apart : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ c, old c x → old c y →
    Sum.inl y ∉ (D.multiProcess h T).graph.closed (Sum.inl x)

structure MultiProtected (H : Transfers V C) (old : C → V → Prop) : Prop
    extends D.MultiSeparated h T old where
  all : ∀ x ∈ S, ∀ c, old c x → ∀ e, x ∈ H.ends e
  near : ∀ x ∈ S, ∀ y ∈ S, ∀ c, old c x →
    Sum.inl y ∈ (D.multiProcess h T).graph.closed (Sum.inl x) → y ∈ H.ends c

theorem multi_protect_pre (H : Transfers V C) (ends : C → Finset V) (s : D.Screen)
    (eq : s.near = MultiTotal.First.Contacts.near G d θ X A j)
    (guardEnd : H.ends = D.multi_protectEnds h ends)
    (dis : Pairwise fun i j => Disjoint (ends i) (ends j))
    (ind : ∀ c, ∀ v ∈ ends c, ∀ y ∈ ends c, v ≠ y → y ∉ s.near v) :
    D.MultiProtected h T H (fun c x => x ∈ ends c) := by
  have all (x) (c) (free : x ∈ ends c) (e : C) : x ∈ H.ends e := by
    rw [guardEnd]
    exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_univ _, free⟩)
  refine ⟨⟨?_,?_⟩,fun x _ => all x,?_⟩
  · intro x _ c e hx hy
    exact by_contra fun ne => disjoint_left.mp (dis ne) hx hy
  · intro x hx y _ ne c fx fy adj
    exact ind c x fx y fy ne (((D.multi_closed_iff h s eq x hx y).mp adj).resolve_left ne.symm)
  · intro x _ y hy c free adj
    by_cases same : y = x
    · exact same.symm ▸ all x c free c
    rw [guardEnd]
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨x, free, mem_filter.mpr ⟨hy, same, adj⟩⟩)

variable {H : Transfers V C} {old : C → V → Prop}

theorem multi_separated_switch (K : Trial V C n → Prop) (z : Run (Trial V C n) R)
    (pack : D.Pack H K) (pre : D.MultiProtected h T H old)
    (sel : ∀ p, K p → (D.multiProcess h T).schedule.selected R z p)
    (pos : ∀ p, K p → 0 < (D.multiProcess h T).weight p) :
    D.MultiSeparated h T (predicted S old K) := by
  constructor
  · intro x hx c e b a
    rcases b with prev | ⟨p,hp,rfl,he⟩ <;> rcases a with before | ⟨q,hq,rfl,hf⟩
    · exact pre.unique x hx c e prev before
    · exact (pack.permitted hq hf (pre.all x hx c prev q.1)).elim
    · exact (pack.permitted hp he (pre.all x hx e before p.1)).elim
    · exact congrArg Prod.fst (D.multi_realEnd_unique h T K z sel hp hq he hf)
  · intro x hx y hy ne c b a adj
    rcases b with prev | ⟨p,hp,hc,he⟩ <;> rcases a with before | ⟨q,hq,hd,hf⟩
    · exact pre.apart x hx y hy ne c prev before adj
    · subst c
      exact pack.permitted hq hf (pre.near x hx y hy _ prev adj)
    · subst c
      exact pack.permitted hp he (pre.near y hy x hx _ before ((D.multiMenu h).closed_symm adj))
    · exact D.multi_realEnd_apart h T K z sel hp hq (pos p hp) (hc.symm.trans hd) he hf ne adj

end
end TotalColoring.Oriented.System

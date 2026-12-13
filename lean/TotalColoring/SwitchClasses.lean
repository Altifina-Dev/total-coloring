import TotalColoring.RouteJoint

/-! A physical graph omits the shortcut edges of the walk. Its early
color classes are matchings. The matrix conditions refer to the
classes after the transfers, away from their changed vertices. -/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk
open scoped Classical
noncomputable section

variable {V C : Type} {G : SimpleGraph V} {n : ℕ}

structure Classes (G : SimpleGraph V) (C : Type) where
  edge : C → V → V → Prop
  sub : ∀ {c x y}, edge c x y → G.Adj x y
  symm : ∀ {c x y}, edge c x y → edge c y x
  unique : ∀ {c x y z}, edge c x y → edge c x z → y = z
  color : ∀ {c d x y}, edge c x y → edge d x y → c = d

def Classes.free (A : Classes G C) (c : C) (x : V) := ∀ y, ¬A.edge c x y

variable [Fintype V] [DecidableEq V] {S : Finset V} {T τ : ℝ} (D : System C S n T τ)
    (H : Transfers V C) (A : Classes G C)

structure Realization : Prop where
  matching : ∀ c x y, x ∉ H.used c → y ∉ H.used c → 0 < D.M c x y →
    A.edge c x y ∨ (x ∉ S ∧ y ∉ S ∧ A.free c x ∧ A.free c y)
  jump : ∀ c x y, 0 < damped (D.R c) (D.K c) D.σ D.t x y →
    (x ∉ S ∧ y ∉ S ∧ ¬G.Adj x y) ∨
      (G.Adj x y ∧ ((∀ k, ¬A.edge k x y) ∨ ∃ e ∈ H.inserted, sameEdge e.1 e.2 x y))

structure Pack (K : Trial V C n → Prop) : Prop where
  allowed : ∀ p, K p → H.safe p ∧ 0 < full S D.weights p
  separate : ∀ p q, K p → K q → q ≠ p →
    (q.1 = p.1 → Disjoint (visits p) (visits q)) ∧
    ∀ e ∈ jumpsOf p, ∀ i, ¬sameEdge e.1 e.2 (q.2.2.2.2 i).1 (q.2.2.2.2 i).2

def changed (K : Trial V C n → Prop) (c : C) (x : V) :=
  ∃ q, K q ∧ q.1 = c ∧ x ∈ visits q

variable {D H} {K : Trial V C n → Prop} (F : D.Pack H K)

include F in
theorem Pack.same {p q : Trial V C n} (hp : K p) (hq : K q) (hc : p.1 = q.1)
    {x : V} (hx : x ∈ visits p) (h'x : x ∈ visits q) : p = q := by
  by_contra ne
  exact disjoint_left.mp ((F.separate p q hp hq (Ne.symm ne)).1 hc.symm) hx h'x

include F in
theorem Pack.untouched {p : Trial V C n} (hp : K p)
    {x : V} (hx : x ∈ visits p) : x ∉ H.used p.1 :=
  disjoint_left.mp (F.allowed p hp).1.2.2.1 hx

omit [Fintype V] [DecidableEq V] in
theorem shared_edge {u v r s x y : V} (h : sameEdge u v x y) (k : sameEdge r s x y) :
    sameEdge u v r s := by
  rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)

end
end TotalColoring.Oriented.System

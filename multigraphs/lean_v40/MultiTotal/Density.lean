import MultiTotal.Statements
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Section 3. Contraction preserves the multiplicity estimate on positive
odd sets, even though it can increase the actual maximum multiplicity. -/

namespace MultiTotal

open Finset
open scoped Classical
noncomputable section

namespace Graph

variable {V E : Type} [Fintype E] (G : Graph V E)

def inside (S : Finset V) := univ.filter fun e => G.a e ∈ S ∧ G.b e ∈ S
def boundary (S : Finset V) := univ.filter fun e => ¬ (G.a e ∈ S ↔ G.b e ∈ S)
def outside (S : Finset V) := univ \ G.inside S

def surplus (r : ℕ) (S : Finset V) : ℤ :=
  2 * ((G.inside S).card : ℤ) - r * ((S.card : ℤ) - 1)

def Sparse (r : ℕ) : Prop :=
  ∀ X : Finset V, Odd X.card → 3 ≤ X.card → 2 * (G.inside X).card ≤ r * (X.card - 1)

def Controlled (r p : ℕ) : Prop :=
  ∀ X : Finset V, Odd X.card → 3 ≤ X.card → 0 < G.surplus r X →
    2 * (G.inside X).card ≤ p * X.card * (X.card - 1)

structure Peak (r : ℕ) (S : Finset V) : Prop where
  odd : Odd S.card
  size : 3 ≤ S.card
  pos : 0 < G.surplus r S
  best : ∀ X : Finset V, Odd X.card → G.surplus r X ≤ G.surplus r S

/-- A total coloring after identifying S. The collapsed vertex receives z. -/
structure Exterior (S : Finset V) (k z : ℕ) (u : V → ℕ) (c : E → ℕ) : Prop where
  zlt : z < k
  vert : ∀ v, u v < k
  same : ∀ v ∈ S, u v = z
  adj : ∀ e ∈ G.outside S, u (G.a e) ≠ u (G.b e)
  proper : G.Proper (G.outside S) c
  edge : ∀ e ∈ G.outside S, c e < k ∧ ∀ v, G.Inc v e → c e ≠ u v
  inj : Set.InjOn c ↑(G.boundary S)

/-- The colors on the edges at the auxiliary vertex must be distinct.
The map c gives colors on the interior and boundary, u on the vertex tokens. -/
structure Represent (S : Finset V) (k : ℕ) (u : V → ℕ) (c : E → ℕ) : Prop where
  vert : ∀ v ∈ S, u v < k
  edge : ∀ e ∈ G.inside S ∪ G.boundary S, c e < k
  vinj : Set.InjOn u ↑S
  binj : Set.InjOn c ↑(G.boundary S)
  sep : ∀ v ∈ S, ∀ e ∈ G.boundary S, u v ≠ c e
  proper : G.Proper (G.inside S ∪ G.boundary S) c
  avoid : ∀ v ∈ S, ∀ e ∈ G.inside S, G.Inc v e → c e ≠ u v

/-- Candidate vertex colors on S, with the old exterior vertex colors u
and boundary colors c fixed. At most one vertex will use a boundary color. -/
structure Assigned (S : Finset V) (k : ℕ) (u : V → ℕ) (c : E → ℕ) (w : V → ℕ) : Prop where
  vert : ∀ v ∈ S, w v < k
  inj : Set.InjOn w ↑S
  adj : ∀ v ∈ S, ∀ e ∈ G.boundary S, G.Inc v e →
    ∀ x, G.Inc x e → x ∉ S → w v ≠ u x
  avoid : ∀ v ∈ S, ∀ e ∈ G.boundary S, G.Inc v e → c e ≠ w v
  plan : (∀ v ∈ S, ∀ e ∈ G.boundary S, w v ≠ c e) ∨
    (2 * S.card ≤ (G.boundary S).card ∧
      ∃ x ∈ S, (∀ v ∈ S, v ≠ x → ∀ e ∈ G.boundary S, w v ≠ c e) ∧
        ∃ spare < k, (∀ v ∈ S, w v ≠ spare) ∧ ∀ e ∈ G.boundary S, c e ≠ spare)

end Graph

/-- The cited Theorem 2.2, kept visible as an input wherever used. -/
def GoldbergSeymour : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (r : ℕ),
    G.delta + 1 ≤ r → G.Sparse r → G.index ≤ r

end
end MultiTotal

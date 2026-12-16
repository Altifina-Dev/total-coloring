import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Push

/-! Loopless multigraphs with distinct edge names. Endpoint order carries no constraint.
Colors have natural number names. The palette of size k is range k. -/

namespace MultiTotal

structure Graph (V E : Type) where
  a : E → V
  b : E → V
  ne : ∀ e, a e ≠ b e

namespace Graph

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} (G : Graph V E)

def Inc (v : V) (e : E) : Prop := G.a e = v ∨ G.b e = v

def star (L : Finset E) (v : V) : Finset E := L.filter (G.Inc v)

@[simp] theorem mem_star {e : E} {L : Finset E} {v : V} :
    e ∈ G.star L v ↔ e ∈ L ∧ G.Inc v e := mem_filter

def Matching (M : Finset E) : Prop := ∀ v, (G.star M v).card ≤ 1

def Oriented (R : Finset E) (T : Finset V) : Prop :=
  ∃ f : E → V, Set.InjOn f ↑R ∧ ∀ e ∈ R, G.Inc (f e) e ∧ f e ∈ T

def Avoids (M : Finset E) (W : Finset V) : Prop :=
  ∀ e ∈ M, ∀ v, G.Inc v e → v ∉ W

def Proper (L : Finset E) (c : E → ℕ) : Prop := ∀ v, Set.InjOn c ↑(G.star L v)

def Paint (L : Finset E) (P : Finset ℕ) (S : V → Finset ℕ) : Prop :=
  ∃ c : E → ℕ, G.Proper L c ∧ ∀ e ∈ L, c e ∈ P ∧ ∀ v, G.Inc v e → c e ∉ S v

end
end Graph
end MultiTotal

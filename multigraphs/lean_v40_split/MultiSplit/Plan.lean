import MultiSplit.CellTests
import MultiTotalNext.RoundSets
import TotalColoring.SplitError

/-!
Input and output for Lemma 14.2. Edge names are retained on both
sides of a division. The two orientations of a reserved edge play
different roles, so the high endpoint is recorded explicitly.
-/

namespace MultiTotal.Division

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

def a₀ (p : ℕ) : ℝ := 8 * p + 97
def a₁ (p : ℕ) (z : ℝ) : ℝ := 2 ^ (p+2) * (a₀ p + 1) / z
def b₀ (p : ℕ) (z : ℝ) : ℕ := ⌈(a₀ p + 1) / z⌉₊

variable {V E : Type}

/-- Ordinary vertices X and high vertices W are regular.
The remaining vertices represent the grouped cores. The index
of a cell is absent precisely on X. A non-bipartite cell may
use the constant side label. Each of the p classes is a bit. -/
structure Plan (G : Graph V E) (J : Type) (p : ℕ) where
  X : Finset V
  W : Finset V
  sep : Disjoint X W
  cell : V → Option J
  cells : ∀ x, cell x = none ↔ x ∈ X
  side : V → Bool
  realEdge : E → Prop
  lab : V → E → Fin p → Bool
  R : Finset E
  u : E → V
  v : E → V
  reserve : ∀ e ∈ R, G.Joins e (u e) (v e) ∧ u e ∈ W ∧ v e ∉ X ∧
    v e ∉ W ∧ cell (u e) = cell (v e) ∧ side (u e) = side (v e) ∧ realEdge e

namespace Plan

variable {G : Graph V E} {J : Type} {p : ℕ} (P : Plan G J p)

def cl (A : Finset E) (x : V) (j : Fin p) :=
  ((G.star A x).filter fun e => P.lab x e j = true).card

def count (A : Finset E) (t : CellTest V J) :=
  (A.filter (cellMatch G P.X P.W P.cell P.side P.realEdge t)).card

def signed [Fintype V] (A : Finset E) (i : J) : ℝ :=
  ∑ x, if x ∉ P.W ∧ P.cell x = some i then
    (if P.side x then (1:ℝ) else -1) * (G.star A x).card else 0

variable [DecidableEq E]

def saved (A : Finset E) := A ∩ P.R
def rest (A : Finset E) := A \ P.saved A
def bag (A : Finset E) (x : V) := row P.u (P.saved A) x

structure Ready (A : Finset E) (k : ℕ) (z : ℝ) : Prop where
  regular : ∀ x, x ∈ P.X ∨ x ∈ P.W → (G.star A x).card = k
  bound : ∀ x, (G.star A x).card ≤ k
  many : ∀ x ∈ P.W, z * k ≤ ((P.bag A x).card:ℝ)

variable [Fintype V]

/-- All discrepancies refer to the same subgraph U of A.
The induced edge bound uses the original degree k. -/
structure Good (A U : Finset E) (k m N : ℕ) (z : ℝ) : Prop where
  sub : U ⊆ A
  regular : ∀ x, x ∈ P.X ∨ x ∈ P.W → (G.star U x).card = m
  classes : ∀ x, x ∈ P.X ∨ x ∈ P.W → ∀ j,
    |(P.cl U x j:ℝ) - ((m:ℝ)/k) * P.cl A x j| ≤ a₁ p z
  bags : ∀ x ∈ P.W, |((P.bag U x).card:ℝ) - ((m:ℝ)/k) * (P.bag A x).card| ≤ a₁ p z
  degree : ∀ x, |((G.star U x).card:ℝ) - ((m:ℝ)/k) * (G.star A x).card| ≤ a₁ p z
  signs : ∀ i, |P.signed U i - ((m:ℝ)/k) * P.signed A i| ≤ a₁ p z
  cells : ∀ t, |(P.count U t:ℝ) - ((m:ℝ)/k) * P.count A t| ≤ a₁ p z
  induced : ∀ S ⊆ P.X, S.card ≤ N →
    |mass U (inSet G S) - ((m:ℝ)/k) * mass A (inSet G S)| ≤ 3 * err k * S.card

end Plan
end
end MultiTotal.Division

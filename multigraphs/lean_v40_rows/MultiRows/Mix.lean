import MultiRows.PairRows
import MultiRows.Grouped

/-! The same proportional estimate on the two kinds of core.
The reserve on representatives was split as an aggregate. On
uncompressed paired shores we add the individual label errors. -/

namespace MultiTotal.Rows

open Finset Graph TotalColoring.Host Physical Division Walk
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p k j : ℕ} {θ z : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [Fintype J] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

variable {ξ t η b L : ℝ}

local notation "G₀" => expanded C G Q
local notation "R₀" => reserved C G Q O
local notation "A₀" => A C G N d
local notation "B₀" => Physical.B C G N d
local notation "S₀" => live C G N d
local notation "wt" => Grouping.weight (P := P) G

def Shape (C : Grouping P J) (G : Graph V E) (μ N d : ℕ) (η ξ : ℝ) :=
  ∀ i, i ∉ C.K ∨ P.opposite i ≠ i →
    8*(1/(10*(μ:ℝ)))*d ≤ ((P.part i).card:ℝ) ∧
    ((P.part i).card:ℝ) ≤ ((N:ℝ)+2)*d ∧
    Grouping.weight (P := P) G (P.part i) ≤ η*d^2 ∧
    |((P.part i).card:ℝ) - (P.part (P.opposite i)).card| ≤ η*d ∧
    ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card:ℝ) ≤ ξ*d

def Shore (G : Graph V E) (Q : G.PadGraphs C.pads N d)
    (O : Finset ↥(G.activePad P C.K C.opp Q)) (k : ℕ) (t : ℝ) (U : Finset V) :=
  Split (expanded C G Q) (reserved C G Q O) (U.map (orig C G N d)) (Grouping.weight (P := P) G U) d k t ∧
    ∀ x ∈ U.map (orig C G N d), (((expanded C G Q).star (reserved C G Q O) x).card:ℝ) ≤ 0.001*k

omit [Fintype J] in
theorem grouped (g : Accounting.ReservedTotals B (C.support G Q reg) O k)
    (cap : ∀ i ∉ C.K, ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card:ℝ) ≤ 2*(θ*d))
    (dp : 0 < (d:ℝ)) (gl : 2*(θ*d) ≤ 0.001*k)
    (lg : d*(Real.log d)^3 ≤ t) (i : J) (w : Bool) :
    Shore G Q O k t (if w then C.L i else C.R i) := by
  refine ⟨?_,fun x hx => (group_row Q reg O cap i w x hx).trans gl⟩
  have eq (a : ℝ) : (k:ℝ)/d*a = k*(a/(d:ℝ)^2)*d := by field_simp
  rw [Split,eq]
  exact (group_shore g i w).trans lg

theorem shores (h : Entry.Reserved R.frame O k N j z)
    (g : Accounting.ReservedTotals B (C.support G Q reg) O k) (labels : R.ExactLabels)
    (spec : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (shape : Shape C G μ N d η ξ)
    (cap : ∀ i ∉ C.K, ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card:ℝ) ≤ 2*(θ*d))
    (dp : 0 < (d:ℝ)) (gl : 2*(θ*d) ≤ 0.001*k)
    (lg : d*(Real.log d)^3 ≤ t) (nn : 0 ≤ a₁ p z+5)
    (tc : ((N:ℝ)+2)*d*(a₁ p z+5) ≤ t)
    (lc : (k:ℝ)/d*(ξ*d)+(a₁ p z+5) ≤ 0.001*k)
    (i : Core C) : Shore G Q O k t (lhs C i) ∧ Shore G Q O k t (rhs C i) := by
  cases i with
  | inl i =>
    exact ⟨grouped g cap dp gl lg i true,grouped g cap dp gl lg i false⟩
  | inr i =>
    have pair (a : C.K) (ha : C.pads.opposite a ≠ a) : Shore G Q O k t (P.part a.val) := by
      obtain ⟨_,sz,_,_,point⟩ := shape a.val (.inr fun eq => ha (Subtype.ext eq))
      exact pair_rows R h labels spec dp nn tc lc a ha sz point
    have ne : C.pads.opposite i.val ≠ i.val := fun eq => i.paired (congrArg Subtype.val eq)
    exact ⟨pair i.val ne,pair (C.pads.opposite i.val) (fun eq => ne
      (eq.symm.trans (C.pads.inv i.val)))⟩

end
end MultiTotal.Rows

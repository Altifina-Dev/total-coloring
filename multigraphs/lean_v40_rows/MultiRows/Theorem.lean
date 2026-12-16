import MultiRows.Matrix
import MultiRows.Shapes
import MultiPhysical.Choice

/-! Initial painting, with all reserve row and mass estimates
on exactly the expanded graph used to choose the tests. -/

namespace MultiTotal.Rows

open Finset Graph TotalColoring.Host Physical Division Walk
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N p k j : ℕ} {θ z : ℝ} {C : Grouping P J}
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

open Accounting

set_option maxHeartbeats 3200000 in
theorem reserve_painting {r m : ℕ} {a ε l : ℝ} (p₀ : Conclusion R r j m z a b)
    (regularity : ∀ x, G.deg x = d)
    (hm : (G.padHost C.pads Q).mu ≤ μ)
    (labels : R.ExactLabels)
    (spec : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (shape : Shape C G μ N d η ξ)
    (cap : ∀ i ∉ C.K, ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card:ℝ) ≤ 2*(θ*d))
    (s : Scale μ N d p θ z ξ η t b L)
    (ne : ∀ i, (P.part i).Nonempty) (ep : 0 < ε) (small : 4*b ≤ ε)
    (bound : 4*(4*b*d/ε)+Stage.allowance d ≤ l) :
    ∃ k O, Entry.Reserved R.frame O k N j z ∧ ReservedTotals B (C.support G Q reg) O k ∧
    Shortcut.Data (G₀) (reserved C G Q O) (A₀) (B₀) (S₀) d (20*z) k L μ ∧
    (∀ i, ∑ y ∈ (A₀) i ∪ (B₀) i, (((G₀).star (reserved C G Q O) y).card:ℝ) / k ≤ 4*b*d) ∧
    Chosen R O r (20*z) a b k l
      (assign (S₀) (coreMass (G₀) (reserved C G Q O) (A₀) (B₀) k) ε) := by
  obtain ⟨k,O,h,g,run⟩ := Physical.choose R spec p₀ ne ep small bound
  obtain ⟨p,total⟩ := matrix R h g regularity hm labels spec shape cap s
  exact ⟨k,O,h,g,p,total,run k L p total⟩

end
end MultiTotal.Rows

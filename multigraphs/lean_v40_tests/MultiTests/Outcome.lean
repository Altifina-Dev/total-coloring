import MultiPhysical.Theorem
import MultiRows.Theorem

/-! The early matching statement on the actual graph. The original
matchings, reserve, compressed recoloring and changes are retained
together for use in the late coloring. -/

namespace MultiTotal.Tests

open Physical Finset Graph TotalColoring.Host Inputs Restriction Walk
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [DecidableRel G.underlying.Adj] {μ d N p : ℕ} {θ : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}

variable [Fintype J] {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p)
    (Z : Finset V) (L : Finset (Finset V))

local notation "S" => live C G N d
local notation "f" => (fun x : ↥(vertices C G N d) => B.project (Subtype.val x))
local notation "H" => Support.graph (C.support G Q reg) B
local notation "K" => ground C G Q
local notation "T" => vertices C G N d
local notation "A₀" => A C G N d
local notation "B₀" => Physical.B C G N d
local notation "G₀" => expanded C G Q

open Accounting

set_option maxHeartbeats 2700000 in
def Outcome (r j : ℕ) (z₀ η b κ δ q w ν : ℝ) : Prop :=
  ∃ k O, Entry.Reserved R.frame O k N j z₀ ∧ ReservedTotals B (C.support G Q reg) O k ∧
  ∃ e : ↥T → Option (Core C), ∃ (M : Fin r → Finset ↥(G.activePad P C.K C.opp Q)), ∃ D F,
    ∃ h : Estimates R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
      (tests S f e) R.neighborhoods O N (20*z₀) η b M D F,
    Boundary C G Q M (20*z₀) η ∧ Grouped B (C.support G Q reg) M D F b ∧
    ∃ P₀, Pairs B (C.Aux G N d) P₀ ∧
      Start (G₀) (reserved C G Q O) S f (surviving M D (K)) (embed (activeGraph C G Q) (T) E h.family)
        (H) (coloring h.family (K)) P₀ (sides B N) e d N k (20*z₀) (κ*(1/(10*(μ:ℝ)))*d) ∧
      UseCounts f (surviving M D (K)) (embed (activeGraph C G Q) (T) E h.family)
        (coloring h.family (K)) P₀ (sides B N) (A C G N d) (Physical.B C G N d)
        (layout B Q) (20*z₀) η b d ∧
      ∃ weight Y,
        GroupBalance.Balanced (H) ((S).image f) (sides B N) (coloring h.family (K))
          P₀ weight d (20*z₀) η b Y ∧
        Shortcut.Completed (G₀) (reserved C G Q O)
          (Expand.classes (surviving M D (K)) (embed (activeGraph C G Q) (T) E h.family) Y)
          (A₀) (B₀) (layout B Q) S G.underlying Z L (orig C G N d) d b (10^8) κ δ q
          ((w^2)^2) ν

end
end MultiTotal.Tests

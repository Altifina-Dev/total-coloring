import MultiResidual.Budget

/-! The reserve and the final early classes are retained
along with all their estimates for the late construction. -/

namespace MultiTotal.Residual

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

local notation "W" => regularSet C G N d

set_option maxHeartbeats 2300000 in
def Late (r late j : ℕ) (z b κ δ q w ν : ℝ) : Prop :=
  ∃ k O, Entry.Reserved R.frame O k N j z ∧ ReservedTotals B (C.support G Q reg) O k ∧
  ∃ (M Y₁ Y₂ : Fin r → Finset (↥K ⊕ E)) (paint : ↥T → Option (Fin r)),
    Shortcut.Early (G₀) (reserved C G Q O) M (A₀) (B₀) (layout B Q)
      (S) G.underlying Z L (orig C G N d) d b (10^8) κ δ q ((w^2)^2) ν Y₁ Y₂ paint ∧
    (∀ c, Y₂ c ⊆ reserved C G Q univ) ∧
    Remaining (G₀) (left C G Q Y₂) (reserved C G Q O ∩ left C G Q Y₂)
      W S late d μ k R.frame.n R.frame.g ∧
    ∀ v ∈ S, paint v = none → ((G₀).star (left C G Q Y₂) v).card = late - 2

variable {r late j : ℕ} {z η b κ δ q w ν : ℝ}

set_option maxHeartbeats 2900000 in
theorem from_early (h : Tests.Outcome R Z L r j z η b κ δ q w ν)
    (virt : R.W = G.virt C.pads Q) (hm : (G.padHost C.pads Q).mu ≤ μ)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (regularity : ∀ x, G.deg x = d) (bounds : G.PadBounds P N d)
    (cap : ∀ i ∉ C.K, ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card:ℝ) ≤ 2*(θ*d))
    (mp : 0 < μ) (dp : 0 < d) (lp : 2 ≤ late) (pal : r + late = d + 2)
    (upper : (late:ℝ) ≤ 2*(20*z)*d)
    (cost : 4*(d:ℝ)^((7:ℝ)/8) + (Division.a₁ p z+5) ≤ z*d/2)
    (small : 2*(θ*d) ≤ 1/(10*(μ:ℝ))*late/100) :
    Late R Z L r late j z b κ δ q w ν := by
  obtain ⟨k,O,res,tots,e,M,D,F,est,_,_,_,_,_,_,_,Y,_,Y₁,Y₂,paint,early,_⟩ := h
  have done := after_early R est Y res virt hm pads regularity bounds cap mp dp lp
    pal upper cost small early
  exact ⟨k,O,res,tots,_,Y₁,Y₂,paint,early,allowed C G Q est.family Y early.allowed,done⟩

end
end MultiTotal.Residual

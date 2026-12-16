import MultiResidual.Endpoints
import MultiResidual.Paired
import MultiResidual.TraceLive
import MultiResidual.TracePaired
import MultiResidual.Live
import MultiTests.Outcome

/-! All late-degree bounds and the induced gap from the
same witnesses as the early coloring. -/

namespace MultiTotal.Residual

open Finset Graph TotalColoring.Host Physical Inputs Prepare
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N p k j : ℕ} {θ z : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} [Fintype J]

variable {Q : G.PadGraphs C.pads N d} {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

local notation "H" => Support.graph (C.support G Q reg) B

local notation "G₀" => expanded C G Q
local notation "T" => vertices C G N d
local notation "K" => ground C G Q

variable [DecidableEq E] {r late : ℕ} {η b δ : ℝ} {I₁ I₂ : Type}
    {L Z : I₁ → Finset (B.Point (C.Aux G N d))}
    {Y₀ R₀ : I₂ → Finset (B.Point (C.Aux G N d))}
    {X U : Finset (Finset (B.Point (C.Aux G N d)))}
    {M : Fin r → Finset ↥(G.activePad P C.K C.opp Q)}
    {D F : Fin r → Finset (B.Point (C.Aux G N d) × B.Point (C.Aux G N d))}
    (h : Estimates R.frame L Z Y₀ R₀ X U O N δ η b M D F)
    (Y : (unionGraph h.family (ground C G Q)).Painting (Fin r))

local notation "A₀" => Expand.classes (surviving M D (K)) (embed (activeGraph C G Q) (T) E h.family) Y

local notation "W" => regularSet C G N d
local notation "S" => live C G N d
local notation "O₀" => reserved C G Q O

variable [DecidableRel G.underlying.Adj]
    {Z₀ : Finset V} {L₀ : Finset (Finset V)} {κ δ₀ q w ν : ℝ}

set_option maxHeartbeats 3200000 in
theorem after_early (res : Entry.Reserved R.frame O k N j z)
    (virt : R.W = G.virt C.pads Q) (hm : (G.padHost C.pads Q).mu ≤ μ)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (regularity : ∀ x, G.deg x = d) (bounds : G.PadBounds P N d)
    (cap : ∀ i ∉ C.K, ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card:ℝ) ≤ 2*(θ*d))
    (mp : 0 < μ) (dp : 0 < d) (lp : 2 ≤ late) (pal : r + late = d + 2)
    (upper : (late:ℝ) ≤ 2*(20*z)*d)
    (cost : 4*(d:ℝ)^((7:ℝ)/8) + (Division.a₁ p z+5) ≤ z*d/2)
    (small : 2*(θ*d) ≤ 1/(10*(μ:ℝ))*late/100)
    {Y₁ Y₂ : Fin r → Finset (↥K ⊕ E)} {paint : ↥T → Option (Fin r)}
    (early : Shortcut.Early (G₀) (O₀) (A₀) (A C G N d) (Physical.B C G N d)
      (layout B Q) (S) G.underlying Z₀ L₀ (orig C G N d) d b (10^8) κ δ₀ q ((w^2)^2) ν
      Y₁ Y₂ paint) :
    Remaining (G₀) (left C G Q Y₂) ((O₀) ∩ left C G Q Y₂) W S late d μ k R.frame.n R.frame.g ∧
      ∀ v ∈ S, paint v = none → ((G₀).star (left C G Q Y₂) v).card = late - 2 := by
  have sub := allowed C G Q h.family Y early.allowed
  have low := live_degree C G Q reg pads sub early.matchings early.separate early.unique
    early.label pal lp
  have pair := paired_degree R h Y virt pads sub early.separate early.affected pal dp
  refine ⟨combine R res Y₂ hm mp lp small cap (fun v hv => (low v hv).1) ?_ ?_,
    fun v hv => (low v hv).2⟩
  · intro i hi x hx
    exact (pair i hi x hx).trans (virtual_budget R res virt regularity bounds dp upper
      cost i x hx)
  intro v hv
  by_cases live₀ : v ∈ S
  · have tr := trace_live B Q reg O pads v live₀ (early.reserve v)
    have le : (((G₀).star (left C G Q Y₂) v).card:ℝ) ≤ late :=
      Nat.cast_le.mpr ((low v live₀).1.trans (Nat.sub_le _ _))
    have nn : 0 ≤ (d:ℝ)^((7:ℝ)/8) := by positivity
    linarith only [tr,le,nn]
  obtain ⟨i,hi,x,hx,rfl⟩ := apart v hv live₀
  have tr := trace_paired R virt pads i hi x hx (early.reserve _)
  have bd := pair i hi x hx
  rw [orig_val]
  linarith only [tr,bd]

end
end MultiTotal.Residual

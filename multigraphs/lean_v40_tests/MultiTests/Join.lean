import MultiTests.Outcome
import MultiTests.ActiveRestore
import MultiTests.Sites
import MultiTests.Numbers

/-! The matching union of Proposition 14.3 determines the
reserve, the balancing problem and both switches. No choice
of a second initial painting is needed. -/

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

variable [Fintype I] {r j m a m₀ : ℕ}
    {ξ η₁ t₁ z₀ η b l n₀ k β α ε κ δ τ τ₁ w q z ν σ a₀ t loss₀ L₀ t₀ : ℝ}

set_option maxHeartbeats 6800000 in
theorem from_conclusion (p₀ : Conclusion R r j m₀ z₀ η b)
    (regularity : ∀ x, G.deg x = d) (hm : (G.padHost C.pads Q).mu ≤ μ)
    (labels : R.ExactLabels) (virt : R.W = G.virt C.pads Q) (eq : R.N = N)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (bounds : G.PadBounds P N d) (ready : Ready N d)
    (shape : Rows.Shape C G μ N d η₁ ξ)
    (cap : ∀ i ∉ C.K, ∀ x ∈ P.part i, ((G.star (G.keptEdges P) x).card:ℝ) ≤ 2*(θ*d))
    (ne : ∀ i, (P.part i).Nonempty)
    (limit : ∀ i w, ((B.shore (C.Aux G N d) i w).card:ℝ) ≤ b*d)
    (small : ∀ i, C.pads.opposite i ≠ i → Inputs.weight C G d i ≤ η)
    (gap : Regions.Gap C G N d k α)
    (ub : ∀ i, ((Regions.cores C G N d i).card:ℝ) ≤ ((N:ℝ)+2)*d)
    (ct : First.Contacts G.underlying d w Z L)
    (incl : ∀ x ∈ Z, orig C G N d x ∈ S)
    (keep : ∀ x ∈ Z, ∀ y ∈ Z, G.underlying.Adj x y → ∃ e ∈ G.keptEdges P, G.Joins e x y)
    (s : Costs N d r μ p j m a θ ξ η₁ t₁ z₀ η b l n₀ k β α ε κ δ τ τ₁ w q z ν σ a₀
      t loss₀ L₀ t₀) :
    Outcome R Z L r j z₀ η b κ δ q w ν := by
  obtain ⟨u,O,res,tot,p,load,chosen⟩ := Rows.reserve_painting R p₀ regularity hm labels pads
    shape cap s.rows ne s.ep s.eb s.bound
  obtain ⟨win,tr,cmp⟩ := Regions.cut_inputs R res p regularity bounds pads gap labels eq limit s.cut
  obtain ⟨M,D,F,h,bnd,g,P₀,pair,start,counts⟩ :=
    Chosen.initial R pads chosen ne virt bounds ready regularity limit small
  have spare : (μ:ℝ)*(2*b*d) ≤ ε*u/2 := by
    have low : 4*z₀*d ≤ (u:ℝ) := by linarith only [p.base]
    exact s.spare.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left low s.ep.le)
      (by norm_num))
  obtain ⟨Y,good,done⟩ := Start.restore_active p (H) (coloring h.family (K)) P₀ (sides B N)
    start counts s.margin (cover B Q reg) s.large s.big s.cap load s.small
    (sites B Q reg bounds s.np ub O) ct incl (neighbor C G Q Z keep)
    (incidence C G Q reg) (size C G Q reg bounds s.np ub)
    s.scale s.np s.pal s.rd s.half s.stop win tr cmp s.ep spare s.lp s.hp s.loss
    s.tp s.enough s.budget s.length s.sc
  exact ⟨u,O,res,tot,_,M,D,F,h,bnd,g,P₀,pair,start,counts,_,Y,good,done⟩

end
end MultiTotal.Tests

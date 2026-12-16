import MultiRegions.Window
import MultiRegions.Transfer
import MultiRegions.Comparison

/-! The three cut hypotheses needed for the return and spread
estimates. These all use the same reserve, the same assigned high
vertices and the same two kinds of mixed core. -/

namespace MultiTotal.Regions

open Finset Graph TotalColoring.Host Physical Division Walk Shortcut
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {μ d N p k j : ℕ} {θ z : ℝ} {C : Grouping P J}
    {B : Packing C G μ d θ} {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [Fintype J] [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p) {O : Finset ↥(G.activePad P C.K C.opp Q)}

variable {ξ t η b L γ α β u n l a : ℝ}

local notation "G₀" => expanded C G Q
local notation "R₀" => reserved C G Q O
local notation "A₀" => A C G N d
local notation "B₀" => Physical.B C G N d
local notation "S₀" => live C G N d
local notation "C₀" => cores C G N d
local notation "H₀" => reserved C G Q univ
local notation "T" => vertices C G N d
local notation "U₀" => C.Aux G N d
local notation "l₀" => (1/(10*(μ:ℝ)))
local notation "Q₀" => Shortcut.reserve (A₀) (B₀) (actual (G₀) (R₀) k)

structure Scale (μ N d p j : ℕ) (z γ n a β α b : ℝ) : Prop where
  large : 10 ≤ d
  np : 1 ≤ (N:ℝ)
  bp : 0 < β
  ap : 0 < α
  zp : 0 < z
  bn : 0 ≤ b
  rep : 2*b ≤ 1/(10*(μ:ℝ))
  param : 1000*(μ:ℝ)*β = a*α
  tiny : 82*(μ:ℝ)*β ≤ a/4
  scale : 45*N*(d:ℝ)^((7:ℝ)/4)/γ ≤ (μ:ℝ)*β*d^2
  first : n+67*(μ:ℝ)*β ≤ N
  second : n+67*(μ:ℝ)*β ≤ 8*n
  fourth : 2*b*(n/(1/(10*(μ:ℝ)))) ≤ a/4
  few : n/(1/(10*(μ:ℝ))) ≤ j
  budget : (N:ℝ)*d*(a₁ p z+5+(Real.log d)^2) + 2*(n/(1/(10*(μ:ℝ))))*d*(Real.log d)^3 ≤
    (d:ℝ)^((7:ℝ)/4)

set_option maxHeartbeats 2400000 in
theorem cut_inputs
    (h : Entry.Reserved R.frame O k N j z)
    (p₀ : Data (G₀) (R₀) (A₀) (B₀) (S₀) d γ k L μ)
    (regularity : ∀ x, G.deg x = d) (bounds : G.PadBounds P N d)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (gap : Gap C G N d a α) (labels : R.ExactLabels) (eq : R.N = N)
    (cap : ∀ i w, ((B.shore (U₀) i w).card:ℝ) ≤ b*d)
    (s : Scale μ N d p j z γ n a β α b) :
    Window (C₀) (Q₀) (S₀) (S₀) (high R) (home R) d N n a μ l₀ β b ∧
    Transfer (G₀) (H₀) (virtualNames C G Q) (restored C G Q) (R₀) (S₀)
      (ordinary C G N d) (C₀) (Q₀) d μ N a β α γ k ∧
    Comparison (G₀) (R₀) (H₀) (C₀) (high R) (home R) d k N n l₀ := by
  have third : 67*(μ:ℝ)*β ≤ a/4 := by
    have := s.bp
    linarith only [s.tiny,show 0 ≤ (μ:ℝ)*β by positivity]
  exact ⟨window R h pads p₀ s.bn s.first s.second third s.fourth,
    transfer (reg := reg) regularity bounds pads gap s.large s.np s.bp s.ap
      s.param s.tiny s.scale p₀,
    comparison R h labels pads (fit p₀ cap s.rep) eq s.few s.zp s.budget⟩

open TotalColoring.StoppedWalk

set_option maxHeartbeats 2200000 in
theorem edge_cut
    (h : Entry.Reserved R.frame O k N j z)
    (p₀ : Data (G₀) (R₀) (A₀) (B₀) (S₀) d γ k L μ)
    (regularity : ∀ x, G.deg x = d) (bounds : G.PadBounds P N d)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (gap : Gap C G N d a α) (labels : R.ExactLabels) (eq : R.N = N)
    (cap : ∀ i w, ((B.shore (U₀) i w).card:ℝ) ≤ b*d)
    (s : Scale μ N d p j z γ n a β α b)
    (Y : Finset ↥T) (small : (Y.card:ℝ) ≤ n*d) (many : a*d ≤ ((Y ∩ S₀).card:ℝ)) :
    β*d ≤ cut (Q₀) Y := by
  obtain ⟨w,tr,compare⟩ := cut_inputs R h p₀ regularity bounds pads gap labels eq cap s
  exact p₀.edge_cut w tr compare Y small many

end
end MultiTotal.Regions

import MultiRegions.Thin
import MultiRegions.Density
import MultiShortcut.Data

/-! The transfer argument uses the ordinary padding region.
The restored graph has the original incidences everywhere
outside that region. -/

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

local notation "Q₀" => Shortcut.reserve (A₀) (B₀) (actual (G₀) (R₀) u)

theorem transfer_step {X F U : Type} [Fintype X] [DecidableEq X] [Fintype F]
    [DecidableEq F] [Fintype U] {D : Graph X F} {A B : U → Finset X} {S : Finset X}
    {Y : Finset F} {δ : ℝ} (p₀ : Data D Y A B S δ γ u L μ) (x y : X) :
    actual D Y u x y ≤ Shortcut.reserve A B (actual D Y u) x y :=
  le_add_of_nonneg_right (extra_nonneg A B _ p₀.nn x y)

include reg in
theorem transfer
    (regularity : ∀ x, G.deg x = d)
    (bounds : G.PadBounds P N d)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (gap : Gap C G N d a α) (large : 10 ≤ d)
    (np : 1 ≤ (N:ℝ)) (bp : 0 < β) (ap : 0 < α)
    (param : 1000*(μ:ℝ)*β = a*α) (tiny : 82*(μ:ℝ)*β ≤ a/4)
    (scale : 45*N*(d:ℝ)^((7:ℝ)/4)/γ ≤ (μ:ℝ)*β*d^2)
    (p₀ : Data (G₀) (R₀) (A₀) (B₀) (S₀) d γ u L μ) :
    Transfer (G₀) (H₀) (virtualNames C G Q) (restored C G Q) (R₀) (S₀)
      (ordinary C G N d) (C₀) (Q₀) d μ N a β α γ u := by
  exact ⟨p₀.dp,p₀.mp,np,bp,ap,p₀.gp,param,tiny,p₀.base,scale,transfer_step p₀,
    fun x _ => Rows.degree C G Q reg univ x,virtual C G Q,
    padding_of_bounds C G Q pads reg large regularity bounds,thin C G Q pads,
    away C G N d,restore_location C G Q,restore_regular C G Q pads regularity,
    density C G Q pads gap⟩

end
end MultiTotal.Regions

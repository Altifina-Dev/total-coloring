import MultiRegions.Respect
import MultiRegions.Induced
import MultiRegions.Total

/-! The selected-region estimate applies to a rounded vertex
set after adding all representatives of every included group.
Taking the preimage preserves each induced count exactly. -/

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

set_option maxHeartbeats 2200000 in
theorem comparison (h : Entry.Reserved R.frame O k N j z)
    (labels : R.ExactLabels)
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (fit : ∀ i, (B.block (U₀) i).card ≤ (C.body i).card)
    (eq : R.N = N) (few : n/l ≤ j) (zp : 0 < z)
    (budget : (N:ℝ)*d*(a₁ p z+5+(Real.log d)^2) + 2*(n/l)*d*(Real.log d)^3 ≤
      (d:ℝ)^((7:ℝ)/4)) :
    Comparison (G₀) (R₀) (H₀) (C₀) (high R) (home R) d k N n l := by
  constructor
  intro Y size whole placed number
  refine ⟨?_,total R h labels pads zp budget Y size whole number⟩
  have count : (cells C G Y).card ≤ j := by
    refine (cells_le C G Y).trans ?_
    exact_mod_cast number.trans few
  have cap : (compressed B Y).card ≤ R.frame.n := by
    change _ ≤ R.N*d
    rw [eq]
    refine (compressed_size B Y fit).trans ?_
    exact_mod_cast size
  have mem := region_eq R Y whole placed
  have bound := h.selected (cells C G Y) count (compressed B Y ∩ R.plan.X)
    inter_subset_right (by rw [mem]; exact cap)
  rw [mem] at bound
  rw [induced B Q reg Y _ (exact_preimage B Y whole) O,
    induced B Q reg Y _ (exact_preimage B Y whole) univ]
  exact bound

end
end MultiTotal.Regions

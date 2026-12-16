import MultiShortcut.System
import MultiShortcut.Estimates
import MultiShortcut.Spread
import MultiShortcut.Return

/-! All colors share the expanded reserve and the stopping parameters.
The occupied cut estimate supplies the expansion test separately for
the matched vertices of each color. -/

namespace MultiTotal.Shortcut.Data

open Finset Matrix Walk TotalColoring.StoppedWalk TotalColoring.Oriented
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R H Z K : Finset E} {U : C → Finset E}
    {A B : I → Finset V} {S O X : Finset V} {home : V → Option I}
    {γ u L N n k α β b₀ b σ z a L₀ T τ loss : ℝ} {μ d m : ℕ}
    (h : Data G R A B S d γ u L μ)
    (inputs : PathInputs G U R A B S u b₀ d b)
    (sc : StopScale d μ m γ L b₀ b σ z n k β a L₀ T τ loss)

local notation "Q" => reserve A B (actual G R u)
local notation "l₀" => (1/(10*(μ:ℝ)))
local notation "C₀" => (fun i => A i ∪ B i)

variable [Fintype C] [DecidableEq C]

include h inputs sc

theorem paths {η : ℝ} (w : Window (C₀) (Q) S S X home d N n k μ l₀ β b₀)
    (tr : Transfer G H Z K R S O (C₀) (Q) d μ N k β α γ u)
    (p : Comparison G R H (C₀) X home d u N n l₀)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*l₀*z) (dis : Pairwise fun i j => Disjoint (U i) (U j))
    (avoid : ∀ j, Disjoint (U j) R) :
    ∃ D : System C S m T τ, Shortcut.PathEstimates G U R A B S u z γ d μ D := by
  obtain ⟨D,names⟩ := h.stopped_of_window inputs sc w tr p
  exact ⟨D,names.estimates h total small inputs.matching dis avoid⟩

end
end MultiTotal.Shortcut.Data

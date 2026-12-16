import MultiFixedColor.Tight
import MultiFixedColor.AreaFilled
import MultiFixedColor.Terms
import MultiFixedColor.Lists

/-! Finish both assignments on the coloring after the trades.
The list theorem is applied to the same palettes. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection Stage TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d n N J μ j r p k : ℕ} {α q : ℕ → ℝ} {β γ w a b η z θ₁ θ₂ κ δ ν t ε : ℝ}
    (X : G.Extraction d n N J α w a β γ) (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first
local notation "C" => Fin r ⊕ Fin p

open Owners Slots

local notation "η₀" => 3*Selection.rate N n

variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G d) → Fin r ⊕ Fin p}

variable (concl : X.FixedConclusions c t ε) (reg : ∀ x, G.deg x = d)
    (sc : FixedColor.RowScale d p a w t c.lam c.ρ ν c.θ θ₂ (3*Selection.rate N n))
    (late : X.FixedColors c p r t θ₂ ν q A f)

include concl reg sc late

set_option maxHeartbeats 2600000 in
theorem finish_fixed (np : 3 ≤ N) (wp : 0 < w) (width : 100*w ≤ a/400)
    (mu : G.mu ≤ μ) (pal : r+p = d+2)
    (terms : FixedColor.Terms N J d μ w t θ₁ z c.ρ α q)
    (ch : FixedColor.Choices μ t a q)
    (large : FixedColor.Large μ N J d t a w q) :
    G.chi ≤ d+2 := by
  obtain ⟨v,u,given⟩ := X.fixed_target_colors c concl reg sc late pal
  have rho : c.ρ ≤ t/100 := by linarith only [sc.close,sc.limits.lt]
  have rate : 3*Selection.rate N n ≤ t/100 := by
    linarith only [sc.paid,sc.tiny,sc.limits.tp]
  obtain ⟨v',u',all,_⟩ := X.fixed_all_colors c concl reg late np terms.tiny terms.size
    sc.limits.tp sc.limits.tl rho rate terms.pay terms.tail pal given
  exact X.fixed_assemble c concl ch large width mu all wp terms.tiny pal

end
end MultiTotal.Graph.Extraction

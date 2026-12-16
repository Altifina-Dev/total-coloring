import MultiFixedTrade.Theorem
import MultiContacts.Built
import MultiTests.Host
import MultiResidual.Cutoff

/-! All inputs for the exchanges come from the same
extraction and reserve. -/

namespace MultiTotal.Graph.Extraction

open Accounting Finset Division Division.Frame Prepare Inputs Selection FixedTrade TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableEq V] [DecidableEq E] [DecidableRel G.underlying.Adj]
    {N d n m μ j r p i l : ℕ} {α : ℕ → ℝ} {β γ w c₀ θ₁ θ₂ η b z κ δ ν q lam ρ : ℝ}
    (X : G.Extraction d n N m α w c₀ β γ) (L : X.later.Tests) (c : Cutoffs N n)

local notation "f₀" => (⌈400/(θ₁*(20*z))⌉₊+8)
local notation "Z₀" => X.later.absorb L

set_option maxHeartbeats 1300000 in
theorem trades_on_host (Z : X.Host L μ j (β/8) (3*b) θ₁ η (θ₁*(20*z)))
    (res : Residual.Late Z.built.setup ((Z₀).exterior G d)
      ((Z₀).targets G d X.A) r p j z b κ δ q w ν)
    (reg : ∀ x, G.deg x = d) (mu : G.mu ≤ μ)
    (parts : X.later.FixedPartBounds c L c₀ (fixedScale μ))
    (geo : FixedTrade.Geometry (X.grouping L) G (X.smallPart c) ((Z₀).exterior G d)
      ((Z₀).targets G d X.A) d p μ θ₁ η b w)
    (scale : 3*rate N n ≤ η)
    (cut : Residual.CutoffBounds μ q c₀ lam ρ w)
    (mp : 1 ≤ μ) (tp : 0 < θ₁) (tl : θ₁ ≤ 1) (ep : 0 < η) (el : η ≤ 1)
    (large : 1 ≤ Real.sqrt η*d) (room : 10^5*(μ:ℝ)*Real.sqrt η/θ₁ ≤ b)
    (num : ∀ k : ℕ, |(k:ℝ)-5*z*d| ≤ 1 → Numeric f₀ μ N d r p k z θ₁ θ₂ (β/8) b η κ δ)
    (kempe : TotalColoring.Kempe.Scale p d i l (w^2) ν q) :
    FixedTrade.Painted (B := Z.packing) (Q := Z.Q) (X.smallPart c) ((Z₀).exterior G d)
      ((Z₀).targets G d X.A) r p θ₁ θ₂ z b η κ δ q w ν := by
  refine painted Z.built.setup res Z.pads Z.built.virtual reg mu
    (X.pad_bounds L c parts cut.unit cut.small) (Contacts.built_labels Z.built)
    Z.built.values.size ?_ geo ?_ kempe
  · rw [Z.built.gap]
    exact num
  · intro j side
    exact Physical.shore_cap Z.packing _ j mp X.positive tp tl ep el
      (X.group_weight L scale j) large room side

end
end MultiTotal.Graph.Extraction

import MultiPath.Misses
import MultiReserve.Common

/-! The number of exceptional starts summed over all early colors,
using the actual matchings of the common recoloring. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {ε : ℝ}

local notation "R₀" => narrow (H) (X) R
local notation "R₁" => narrow (H) (X) R'
local notation "M₀" => coreMass (H₀) (R₀) A B (k:ℝ)
local notation "Q₁" => Walk.step A B (actual (H₀) (R₁) (k:ℝ))
local notation "E₀" => assign S (M₀) ε

variable {G P Q} (c : Common G P Q A B S R R' F θ η γ t ε j k r)
include c

theorem Common.exceptional_total {κ : ℝ} (ep : 0 < ε)
    (room : 9 * (4 * η * d / ε) + allowance d ≤ κ*d/10)
    {U : Fin r → Finset (H).EdgeType}
    (ok : Joint G P Q (X) A B S (E₀) (G.liftNames P Q F) R' r h k γ η L U)
    (i : K) :
    (∑ x ∈ classes G P N d (liftClass (put (X)) (E₀)) i,
      (Round.missed (H) U x : ℝ)) ≤ κ*d/10 := by
  refine (ok.misses.2 i).trans ?_
  have p := c.final
  unfold Prepared at p
  have cmp := p.class_bound (m := (M₀)) (fun x _ => c.same x) ep i
  have eq := map_class (put (X)) (E₀) S (some i)
  rw [c.setting.live_eq] at eq
  unfold classes
  rw [← eq, card_map]
  linarith only [cmp,room]

end
end MultiTotal.Stage

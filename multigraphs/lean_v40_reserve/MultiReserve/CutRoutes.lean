import MultiReserve.Common
import MultiStep.Restore

/-! All tests for assigning starts and the common pair of matrices
come from the earlier choices. The remaining graph hypothesis for
the return test is a cut certificate on the active vertices with
the restored names adjoined. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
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

set_option maxHeartbeats 1500000 in
theorem Common.cut_routes {E' : Type} [Fintype E'] [DecidableEq E']
    {J : Graph (↥(active G P N d)) E'} {H' Z K' W : Finset E'} {O : Finset (↥(active G P N d))}
    {n q β α w a b t₀ : ℝ}
    (cutData : CutData J H' Z K' W S O (fun i => A i ∪ B i) (Q₁) d n q β α k w a b)
    (tiny : 2.5 * β ≤ 0.9 * n) (small : 1000 * η ≤ 1) (tp : 0 < t₀)
    (enough : 4 / t₀ ≤ n) (budget : t₀ + 2 * (100 / γ) ^ 2 * q + 600 * n * ε / γ ≤ 1 / L)
    (half : d ≤ 2*r) (big : 2 ≤ η*d)
    (ep : 0 < ε) (room : 9 * (4 * η * d / ε) + allowance d ≤ d)
    (lp : 0 < L) (size : 10 * (1+L) * (20 + 30/γ) / γ ≤ N)
    (loss : SmallLoss d (duration γ ((t₀ * β)^2 / (16 * n))) γ L t ((Real.log d)^2)
      (2*10^8*(d:ℝ)^((1:ℝ)/3)) (2*(Real.log d)^2) k) :
    EarlyRoutes G P Q (X) A B S (E₀) (G.liftNames P Q F) R' r
      (duration γ ((t₀ * β)^2 / (16 * n))) k γ η L := by
  apply c.routes half big ep room lp (by unfold duration; omega) size loss
  have p := c.final
  unfold Prepared at p
  exact p.returns_restored small (fun x _ => c.same x) cutData tiny lp tp ep.le enough budget

end
end MultiTotal.Stage

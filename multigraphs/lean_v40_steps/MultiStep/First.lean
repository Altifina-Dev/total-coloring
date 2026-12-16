import MultiStep.Host
import MultiStep.Away
import MultiStep.Return

/-! The matching choice and the distribution of ordinary transfers
use a common union and the originally assigned exceptional classes. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L : ℝ} {F R : Finset (G.padHost P Q).EdgeType}
    {X : Finset (G.PadVertex P N d)} {A B : K → Finset (↥X)} {S : Finset (↥X)}
    {D : (↥X) → ℝ} {e : (↥X) → Option K}

local notation "H" => G.padHost P Q
local notation "H₀" => induced (H) X
local notation "R₀" => narrow (H) X R
local notation "Q₀" => Walk.step A B (actual (H₀) (R₀) u)
local notation "Q₁" => liftKernel (put X) (Q₀)
local notation "E₁" => liftClass (put X) e

set_option maxHeartbeats 1200000 in
theorem first_routes {θ f ε : ℝ} (m : (↥X) → K → ℝ)
    (p : ReserveData (H₀) (R₀) D A B S d N γ η u t l)
    (keep : ∀ x, keepVertex G P x → x ∈ X)
    (ss : S.map (put X) = live G P N d)
    (sides : ∀ k, ∃ i, P.opposite i ≠ i ∧
      (A k).map (put X) = (P.part i).map Function.Embedding.inl ∧
      (B k).map (put X) = (P.part (P.opposite i)).map Function.Embedding.inl)
    (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (Q i))
    (geom : G.Geometry P N d θ η) (half : d ≤ 2*r) (big : 2 ≤ η*d)
    (mult : (H).mu ≤ 2)
    (same : ∀ x ∈ S, ∀ i, m x i = coreMass (H₀) (R₀) A B u x i)
    (ep : 0 < ε) (room : 9 * (4 * η * d / ε) + allowance d ≤ d)
    (fn : 0 ≤ f) (fee : ∀ x, (((H).star F x).card : ℝ) ≤ f)
    (lp : 0 < L) (hp : 0 < h) (size : 10 * (1+L) * (20 + 30/γ) / γ ≤ N)
    (loss : SmallLoss d h γ L t l (2*10^8*(d:ℝ)^((1:ℝ)/3)) f u)
    (ret : Returns S (Q₀) (assign S m ε) h d L)
    (early : BalancedEarly G P Q F R (classes G P N d (liftClass (put X) (assign S m ε))) r γ η) :
    EarlyRoutes G P Q X A B S (assign S m ε) F R r h u γ η L := by
  have away (x : G.PadVertex P N d) (hx : x ∉ X) :=
    actual_away G P Q R u x (fun h => hx (keep x h))
  have sz (i : K) :
      9 * ((S.filter fun x => assign S m ε x = some i).card : ℝ) + allowance d ≤ d :=
    by linarith only [p.class_bound same ep i, room]
  have a := spread_active G P Q p ss away lp hp ret size mult sz early
  exact spread_routes G P Q p keep ss sides pads geom half big fn fee lp hp loss a

end
end MultiTotal.Stage

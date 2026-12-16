import MultiReserve.Setting
import MultiStep.Eligible
import MultiStep.First
import MultiBalance.PaperBalance

/-! Record the initial and final reserve on the same host as the
matching union. The labels used in the balance theorem depend on the
initial reserve. -/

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

structure Common (A B : K → Finset (↥(active G P N d))) (S : Finset (↥(active G P N d)))
    (R R' : Finset (G.padHost P Q).EdgeType) (F : Finset E)
    (θ η γ t ε : ℝ) (j k r : ℕ) : Prop where
  setting : ReserveSetting G P Q A B S θ η γ t k
  initial : Prepared G P Q R A B S η γ t k
  final : Prepared G P Q R' A B S η γ t k
  first : FirstProperty G P Q F R R' j k (t * γ)
  early : BalancedEarly G P Q (G.liftNames P Q F) R'
    (classes G P N d (liftClass (put (X)) (assign S
      (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε))) r γ η

variable {G P Q} (c : Common G P Q A B S R R' F θ η γ t ε j k r)

include c

theorem Common.same (x : ↥(X)) (i : K) :
    (M₀) x i = coreMass (H₀) (R₁) A B (k:ℝ) x i :=
  stable_mass G P Q c.setting.sides c.first _ x i

set_option maxHeartbeats 1200000 in
theorem Common.routes (half : d ≤ 2*r) (big : 2 ≤ η*d)
    (ep : 0 < ε) (room : 9 * (4 * η * d / ε) + allowance d ≤ d)
    (lp : 0 < L) (hp : 0 < h) (size : 10 * (1+L) * (20 + 30/γ) / γ ≤ N)
    (loss : SmallLoss d h γ L t ((Real.log d)^2) (2*10^8*(d:ℝ)^((1:ℝ)/3))
      (2*(Real.log d)^2) k)
    (ret : Returns S (Q₁) (E₀) h d L) :
    EarlyRoutes G P Q (X) A B S (E₀) (G.liftNames P Q F) R' r h k γ η L :=
  first_routes G P Q (M₀) c.final (fun _ => (mem_active G P).mpr)
    c.setting.live_eq c.setting.sides c.setting.pads c.setting.geom half big c.setting.hm
    (fun x _ => c.same x) ep room (by positivity) c.first.host_degree lp hp size loss ret c.early

end
end MultiTotal.Stage

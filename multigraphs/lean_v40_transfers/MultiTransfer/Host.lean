import MultiTransfer.Result
import MultiTransfer.Start
import MultiPath.Launch

/-! Feed the two distributions supplied by the common construction
to the simultaneous selection theorem. The neighborhood and weight
data enter after the recoloring. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "HostG" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (HostG) (X)

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {ε : ℝ}

local notation "R₀" => narrow (HostG) (X) R
local notation "R₁" => narrow (HostG) (X) R'
local notation "M₀" => coreMass (H₀) (R₀) A B (k:ℝ)
local notation "Q₁" => Walk.step A B (actual (H₀) (R₁) (k:ℝ))
local notation "E₀" => assign S (M₀) ε

local notation "F₀" => G.liftNames P Q F
local notation "F₁" => narrow (HostG) (X) (F₀)


variable {G P Q}
local notation "b₀" => 2*10^8*(d:ℝ)^((1:ℝ)/3)
local notation "n₁" => Walk.flowLength γ L h

set_option maxHeartbeats 3000000 in
theorem Common.transfers (c : Common G P Q A B S R R' F θ η γ t ε j k r)
    {U : Fin r → Finset (G.padHost P Q).EdgeType}
    {κ ν τ cap scale z : ℝ} {w m a q y : ℕ} {P' : Type} [Fintype P']
    {W : Finset (Finset (↥(X)))} {f : P' → (↥(X)) → ℝ}
    (room : 12*η*d + 2*(Real.log d)^2 ≤ ε*k/2)
    (group : 9 * (4 * η * d / ε) + allowance d ≤ κ*d/10)
    (ok : Joint G P Q (X) A B S (E₀) (F₀) R' r h k γ η L U)
    (inputs : PathInputs (H₀) (fun j => narrow (HostG) (X) (U j)) (R₁) A B S k η d (b₀))
    {D : TotalColoring.Oriented.System (Fin r) S w (cap/d) τ}
    (screen : D.Screen)
    (cost : Prices d r (n₁) (10^8) ε k (b₀) (allowance d) γ τ
      (2048*10^8/L) κ ν (Walk.misses (H₀) (fun j => narrow (HostG) (X) (U j)) S) S W f m a q y scale z) :
    Walk.Transfers (H₀) (R₁) (F₁) (fun j => narrow (HostG) (X) (U j)) S A B (E₀) k (2048*10^8/(L*d))
      (10^8) κ ν W f (n₁) screen := by
  obtain ⟨avoid,_,dis⟩ := ok.avoid
  obtain ⟨few,total⟩ := c.start_totals cost.ep group ok
  have one (i : Fin r) : SingleLaw (H₀) (R₁) (F₁) ((fun j => narrow (HostG) (X) (U j)) i) A B (E₀) ε k := by
    intro x b hb
    have result := c.exceptional_law inputs room cost.ep i x b hb
    refine ⟨result.1, result.2.1, fun y => le_trans (le_of_eq ?_) (result.2.2 y)⟩
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> rfl
  obtain ⟨C,J,dec,_,_,_,T,_,_,_,_,_,_,_,paint,_,_,_,tests⟩ := ok
  have p := c.final
  unfold Prepared at p
  refine Walk.transfers (m := m) (k := a) (q := q) (H := y) (θ := scale) (z := z) p inputs dis avoid one (fun i => (tests i).2) few
    (fun i => (tests i).1) total screen ?_
  rwa [Fintype.card_fin]

end
end MultiTotal.Stage

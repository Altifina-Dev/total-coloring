import MultiSurvive.Core
import MultiSurvive.Loss
import MultiSurvive.ExteriorLoss

/-!
The two consequences of the exterior split apply to the same set of
surviving reserve names. A shore is tested by its boundary in the
active graph. For a core, the outside count excludes both shores.
-/

namespace MultiTotal.Stage

open Finset Graph Walk TotalColoring.Host TotalColoring.Reserve PadClasses Factor
open scoped Classical

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I]
    (G : Graph V E) (P : Parts I V) {d N r : ℕ} (Q : G.PadGraphs P N d)

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "f" => original G P N d

variable {G P Q} {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {R : Finset (G.padHost P Q).EdgeType} {F : Finset E}
    {Z : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}
    {paint : ↥(active G P N d) → Option (Fin r)} {p : ℕ} {η κ δ : ℝ}
    (rem : Remaining G P Q A B S R F Z paint p η κ δ)

variable {θ₁ γ : ℝ} {j k : ℕ} {small : I → Prop} {x : V} {i : I}
    {lab : G.PadVertex P N d → (G.padHost P Q).EdgeType → Label (θ₁ * γ)}
    {R' : Finset (G.padHost P Q).EdgeType} {z : ℝ}
    (ref : (G.hostClasses P Q small).Refines (θ₁ * γ) d lab)
    (cl : ∀ x q, |(classCount (G.padHost P Q) lab R x q : ℝ) -
      share j * classCount (G.padHost P Q) lab univ x q| ≤ 6)

include rem ref cl

set_option maxHeartbeats 850000 in
theorem Remaining.shore (hx : P.exterior x) (hi : small i) (tp : 0 ≤ θ₁) (gs : γ ≤ 1)
    (many : θ₁*d/4 ≤ G.edgeTo (P.part i) x) (scale : 6 ≤ (d:ℝ)^((7:ℝ)/8)) :
    share j * G.edgeTo (P.part i) x - 4*(d:ℝ)^((7:ℝ)/8) ≤
      (((H₀).star (surviving G P Q R Z ∩ (H₀).boundary ((P.part i).map (f))) ((f) x)).card : ℝ) := by
  have count := shore_initial (G := G) (P := P) (Q := Q) (R := R) (small := small)
    (x := x) (i := i) (θ₁ := θ₁) (γ := γ) (lab := lab) (j := j) ref cl hx hi tp gs many
  exact shore_survives scale count (rem.shore_loss small hx i)

set_option maxHeartbeats 850000 in
theorem Remaining.outside (first : Protect.FirstProperty G P Q F R R' j k z)
    (hx : P.exterior x) (hi : small i) (eq : γ = 4*share j) (ts : θ₁ ≤ 1)
    (few : G.edgeTo (P.part i ∪ P.part (P.opposite i)) x ≤ (1-θ₁/2)*d)
    (tp : 0 ≤ θ₁) (size : (p:ℝ) ≤ 2*γ*d)
    (scale : 16 + 3*(d:ℝ)^((7:ℝ)/8) ≤ θ₁*γ*d/40) :
    θ₁*p/20 ≤ ((Odd.away (H₀) ((P.part i ∪ P.part (P.opposite i)).map (f)) ((f) x) ∩
      surviving G P Q R Z).card : ℝ) := by
  have count := outside_initial (G := G) (P := P) (Q := Q) (R := R) (small := small)
    (x := x) (i := i) (θ₁ := θ₁) (γ := γ) (lab := lab) (j := j) ref cl first hx hi eq ts few
  exact outside_survives tp size scale count (rem.outside_loss small hx i)

end MultiTotal.Stage

import MultiPath.ExceptionalLaw
import MultiPath.Class

/-! Uniform choice at an exceptional start. Since at most two names
can have the same endpoints, the pointwise bound on a terminal is
twice the pointwise bound on a name. -/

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

local notation "F₀" => G.liftNames P Q F
local notation "F₁" => narrow (H) (X) (F₀)

variable {G P Q} (c : Common G P Q A B S R R' F θ η γ t ε j k r)
include c

theorem Common.exceptional_law {b : ℝ} {U : Fin r → Finset (H₀).EdgeType}
    (inputs : PathInputs (H₀) U (R₁) A B S k η d b)
    (room : 12*η*d + 2*(Real.log d)^2 ≤ ε*k/2)
    (ep : 0 < ε) (j' : Fin r) (x : ↥(X)) (i : K) (ex : (E₀) x = some i) :
    let f := singleProb (H₀) (R₁) (F₁) (U j') (A i ∪ B i) x
    (∑ e, f e) = 1 ∧ (∀ e, 0 ≤ f e ∧ f e ≤ 2/(ε*k)) ∧
    ∀ y, (∑ e, if singleEnd (H₀) x e = y then f e else 0) ≤ 4/(ε*k) := by
  have p := c.final
  unfold Prepared at p
  have fee (y : ↥(X)) : (((H₀).star (F₁) y).card : ℝ) ≤ 2*(Real.log d)^2 :=
    (Nat.cast_le.mpr (narrow_star_le (H) (X) (F₀) y)).trans (c.first.host_degree y.val)
  have result := p.single_law (inputs.occupied j' i) fee room x (by
    rw [← c.same x i]
    exact (assigned ex).2) ep
  refine ⟨result.1, result.2.1, fun y => le_trans (le_of_eq ?_) (result.2.2 y)⟩
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> rfl

end
end MultiTotal.Stage

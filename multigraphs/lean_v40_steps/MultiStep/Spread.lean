import MultiStep.Active
import MultiStep.Exceptional

/-! Apply the energy test to the lifted matrix and to the classes
specified before the exchanges. -/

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

theorem spread_active (p : ReserveData (H₀) (R₀) D A B S d N γ η u t l)
    (ss : S.map (put X) = live G P N d)
    (away : ∀ x ∉ X, ∀ y ∈ live G P N d, actual (H) R u x y = 0)
    (lp : 0 < L) (hp : 0 < h) (ret : Returns S (Q₀) e h d L)
    (big : 10 * (1+L) * (20 + 30/γ) / γ ≤ N) (mult : (H).mu ≤ 2)
    (sz : ∀ i, 9 * ((S.filter fun x => e x = some i).card : ℝ) + allowance d ≤ d)
    (early : BalancedEarly G P Q F R (classes G P N d (E₁)) r γ η) :
    SpreadEarly G P Q F R (Q₁) (E₁) r h γ η L := by
  have cap := liftKernel_cap (put X)
    (div_nonneg (by norm_num) (mul_pos p.scale.gp p.scale.dp).le) p.cap
  have ok := lift_returns (put X) e ret
  rw [ss] at ok
  refine spread_early G P Q (Q₁) (E₁) (liftKernel_kernel (put X) p.loss.1)
    (Nat.cast_pos.mp p.scale.dp) p.scale.gp p.scale.gl lp hp cap ok big p.scale.lower
    mult (jump_live (H) X (A := A) (B := B) (by convert p.zones using 1) ss away) ?_ early
  intro i
  rw [classes, ← ss, ← map_class (put X) e S (some i), card_map]
  exact sz i

end
end MultiTotal.Stage

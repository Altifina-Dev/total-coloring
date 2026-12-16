import MultiTransfer.Scale
import MultiMoving.Theorem
import MultiHolder.Scale
import MultiSelected.Budget

/-! Numerical conditions for the two selections on the same
expanded graph. The visit and conflict thresholds are uniform
in the order of the graph and in the test sets. -/

namespace MultiTotal.Shortcut

open Walk Finset Filter
open scoped Classical
noncomputable section

def neighborsCost (d : ℕ) := 2*10^8*(d:ℝ)^((1:ℝ)/3)

def TransferScale (N d n : ℕ) (γ ε τ τ₂ κ ν θ w : ℝ) : Prop :=
  ∃ m k q : ℕ, ∀ r ≤ d, d ≤ 2*r → ∀ u : ℝ, γ*d/5 ≤ u →
    ∀ {V P : Type} [DecidableEq V] [Fintype P]
      (M : Fin r → Finset V) (S : Finset V) (W : Finset (Finset V)) (f : P → V → ℝ),
      Tests d N θ (100*w) M S W f →
      Walk.Prices d r n (10^8) ε u (neighborsCost d) (Stage.allowance d)
        γ τ τ₂ κ ν M S W f m k q (d+2) θ (100*w)

structure SelectionScale (N d m n μ : ℕ) (γ ε κ δ τ τ₁ τ₂ w θ z ν : ℝ) : Prop where
  schedule : Holder.Prices d w θ ν τ₁
  price : Walk.Price N d m (Holder.duration w) (γ/μ) θ z ν (δ/μ) τ τ₁
    ((w^2)^2) (Graph.gain w)
  transfer : TransferScale N d n (γ/μ) (ε/μ) τ τ₂ κ ν θ w
  row : τ + 5*τ₁ ≤ 1/2
  mean : 2 * (100*w) ≤ ν / 4
  big : 20 ≤ κ*(8*(1/(10*(μ:ℝ)))*d)

open TotalColoring.Selection TotalColoring.Flow TotalColoring.Oriented.System

theorem selection_scale {N m n μ : ℕ} {γ ε κ δ τ τ₁ τ₂ w θ z ν : ℝ}
    (gp : 0 < γ) (ep : 0 < ε) (mp : 0 < μ) (dp : 0 < δ)
    (np : 1 ≤ N) (hn : 0 < n)
    (target : Targets τ τ₂ κ ν θ (100*w))
    (schedule : ∀ᶠ d : ℕ in atTop, Holder.Prices d w θ ν τ₁)
    (row : τ + 5*τ₁ ≤ 1/2) (mean : 2*(100*w) ≤ ν/4)
    (zp : 0 < z) (zl : z ≤ 1)
    (room : 2*τ+(selectionError (Holder.duration w) ((w^2)^2) (Graph.gain w)+1)*τ₁ ≤ (w^2)^2/6)
    (budget : lambdaBeta ((w^2)^2) (Graph.gain w)*z ≤ δ/μ/20)
    (tiny : (lambdaBeta ((w^2)^2) (Graph.gain w))^2*(3*z) ≤ (w^2)^2/400)
    (wp : 0 < w) :
    ∀ᶠ d : ℕ in atTop, SelectionScale N d m n μ γ ε κ δ τ τ₁ τ₂ w θ z ν := by
  have mpg : 0 < (μ:ℝ) := Nat.cast_pos.mpr mp
  have den := div_pos gp mpg
  obtain ⟨A,hA⟩ := target.prices den (div_pos ep mpg) (Nat.one_le_cast.mpr np) hn
  obtain ⟨B,hB⟩ := price_threshold m ν np den target.cut (by positivity)
    (div_pos dp mpg) target.pos.le zp zl room budget tiny
  have kp := target.kp
  have pos : 0 < κ*(8*(1/(10*(μ:ℝ)))) := by positivity
  obtain ⟨C,hC⟩ := exists_nat_ge (20/(κ*(8*(1/(10*(μ:ℝ))))))
  filter_upwards [schedule,eventually_ge_atTop A,eventually_ge_atTop B,eventually_ge_atTop C]
    with d timing da db dc
  refine ⟨timing,hB d db,(hA d da).2,row,mean,?_⟩
  rw [← mul_assoc]
  exact (div_le_iff₀' pos).mp (hC.trans (Nat.cast_le.mpr dc))

end
end MultiTotal.Shortcut

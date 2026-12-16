import MultiSelected.Avoid
import MultiSelected.Screen
import TotalColoring.FlowRunBudget

/-! All numerical constraints for simultaneous selection can be
imposed before the graph. The walk length is fixed before the
final degree threshold. -/

namespace MultiTotal.Walk

open TotalColoring.Flow TotalColoring.Selection TotalColoring.Oriented.System
noncomputable section

structure Price (N d m a : ℕ) (γ θ z ν δ τ τ₁ ε g : ℝ) : Prop where
  tau : 0 ≤ τ
  dp : 0 < δ
  zp : 0 < z
  zl : z ≤ 1
  room : 2*τ + (selectionError a ε g + 1)*τ₁ ≤ ε/6
  budget : lambdaBeta ε g*z ≤ δ/20
  avoid : AvoidScale d m γ ε
  screen : ScreenBudget m d (γ/20) z ε (lambdaBeta ε g)
  run : RunBudget N θ ν (δ/2) ε g m a d
  meet : meetBound m (γ/20) ≤ d

variable {N d m a : ℕ} {γ θ z ν δ τ τ₁ ε g : ℝ}

theorem price_threshold (m : ℕ) (ν : ℝ) (np : 1 ≤ N) (gp : 0 < γ) (tp : 0 < θ)
    (ep : 0 < ε) (dp : 0 < δ) (tau : 0 ≤ τ) (zp : 0 < z) (zl : z ≤ 1)
    (room : 2*τ + (selectionError a ε g + 1)*τ₁ ≤ ε/6)
    (budget : lambdaBeta ε g*z ≤ δ/20)
    (tiny : (lambdaBeta ε g)^2*(3*z) ≤ ε/400) :
    ∃ B : ℕ, ∀ d ≥ B, Price N d m a γ θ z ν δ τ τ₁ ε g := by
  obtain ⟨A,hA⟩ := Walk.avoid_scale m gp ep
  obtain ⟨B,hB⟩ := screen_budget m (by positivity : 0 < γ/20) ep tiny
  obtain ⟨C,hC⟩ := run_budget ν ε g m a (by exact_mod_cast np : (1:ℝ) ≤ N)
    tp (by positivity : 0 < δ/2)
  obtain ⟨D,hD⟩ := exists_nat_ge (meetBound m (γ/20))
  refine ⟨max (max A B) (max C D),?_⟩
  intro d hd
  exact ⟨tau,dp,zp,zl,room,budget,hA d (by omega),hB d (by omega),
    hC d (by omega),hD.trans (Nat.cast_le.mpr (by omega))⟩

theorem tolerances (a : ℕ) (ε g δ b : ℝ) (ep : 0 < ε) (gp : 0 < g) (dp : 0 < δ) (bp : 0 < b) :
    ∃ z τ τ₁ : ℝ, 0 < z ∧ z ≤ 1 ∧ 0 < τ ∧ 0 < τ₁ ∧ τ₁ ≤ b ∧ τ + 5 * τ₁ ≤ 1/2 ∧
      2*τ + (selectionError a ε g + 1)*τ₁ ≤ ε/6 ∧
      lambdaBeta ε g*z ≤ δ/20 ∧ (lambdaBeta ε g)^2*(3*z) ≤ ε/400 := by
  let Λ := lambdaBeta ε g
  let x := selectionError a ε g + 1
  have lp : 0 < Λ := by unfold Λ lambdaBeta; positivity
  have xp : 0 < x := by unfold x selectionError lambdaSeven lambdaBeta; positivity
  let z := min 1 (min (δ/20/Λ) (ε/1200/Λ^2))
  let τ := min (1/4) (ε/24)
  let q := min b (min (1/20) (ε/12/x))
  have hs : z ≤ 1 ∧ z ≤ δ/20/Λ ∧ z ≤ ε/1200/Λ^2 := by
    unfold z
    rw [← le_min_iff, ← le_min_iff]
  have ht : τ ≤ 1/4 ∧ τ ≤ ε/24 := le_min_iff.mp (le_refl τ)
  have hq : q ≤ b ∧ q ≤ 1/20 ∧ q ≤ ε/12/x := by
    unfold q
    rw [← le_min_iff, ← le_min_iff]
  refine ⟨z,τ,q,by unfold z; positivity,hs.1,by unfold τ; positivity,
    by unfold q; positivity,hq.1,by linarith only [ht.1,hq.2.1],?_,?_,?_⟩
  · change 2*τ + x*q ≤ _
    linarith only [ht.2,(le_div_iff₀ xp).mp hq.2.2]
  · exact (le_div_iff₀' lp).mp hs.2.1
  · change Λ^2 * (3*z) ≤ _
    linarith only [(le_div_iff₀' (by positivity : 0 < Λ^2)).mp hs.2.2]

end
end MultiTotal.Walk

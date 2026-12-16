import MultiMain.Protection

/-! The extraction threshold lam₀ and protection threshold θ can be
chosen independently. Use the paper's η = 3N/n and the refinement
scale θ₁γ₁. Only the displayed reserve inequality is needed to
supply virtual edges for the replacement process. -/

namespace MultiTotal.Graph

open Finset Selection Protect TotalColoring.Reserve
open scoped Classical
noncomputable section

theorem paper_protection {n N : ℕ} (hn : 0 < n) (hN : 3 ≤ N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) (c : Cutoffs N n)
    (r a γ lam₀ θ : ℝ) (gp : 10 < γ * n) (rp : 0 < r) (scale : 160 * r ≤ a)
    (small : a ≤ 1 / 10000) (lam : c.lam ≤ a / 4) (width : 100 * r ≤ c.ρ)
    (cost : 3 * rate N n ≤ 100 * r) (hl : 0 < lam₀) (tiny : 100 * r ≤ lam₀ ^ 3 / 100)
    (beta : r ^ 2 ≤ lam₀) (j p : ℕ) (hj : 2 ≤ j) (hp : 1 ≤ p)
    (ht : 0 < θ) (ts : θ ≤ 1) (up : 0 < c.θ)
    (reserve : 24*(3*rate N n)/(θ*(4*share j)) ≤ 1/(N:ℝ)) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ ∃ D₀ : ℕ,
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]
        (D : ℕ), D₀ ≤ D → (∀ v, G.deg v = D) → G.mu ≤ 2 →
        ∃ X : G.Extraction D n N J α r a β γ, X.Conclusions c lam₀ ∧
          X.ProtectedHost c (c.θ*(4*share j)) j p θ (3*rate N n) := by
  let τ := c.θ*(4*share j)
  have tp : 0 < τ := by unfold τ share; positivity
  have ep : 0 ≤ 3*rate N n := by unfold rate; positivity
  have es := virtual_small hN (by unfold share; positivity : 0 < θ*(4*share j)) reserve
  have us : c.θ ≤ 1 := by linarith only [c.spread,c.width]
  obtain ⟨J,jmin,β,bp,bs,A,extract⟩ :=
    prepare_factors hn (show 0 < N by omega) α pos c r a γ lam₀ gp rp scale small lam width cost
      hl tiny beta τ tp j hj
  obtain ⟨B,go⟩ := ready N j p hj hp ht ts up us ep es bp tp
  refine ⟨J,jmin,β,bp,bs,max A (max B 4),?_⟩
  intro V E _ _ G _ D hd reg mult
  obtain ⟨ha,hb⟩ := max_le_iff.mp hd
  obtain ⟨large,four⟩ := max_le_iff.mp hb
  obtain ⟨X,concl,Q,pads,host,mu,gap,law,lab,ref,split⟩ := extract G D ha reg mult
  let _ : NeZero D := ⟨X.positive.ne'⟩
  refine ⟨X,concl,Q,pads,host,mu,gap,law,lab,ref,?_⟩
  apply before_tests pads lab (go D large) (X.geometry c concl reg mult four le_rfl)
    reg mult host mu ref
  convert split using 1

end
end MultiTotal.Graph

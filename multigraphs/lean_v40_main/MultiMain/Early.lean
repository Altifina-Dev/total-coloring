import MultiMain.Iterate
import MultiMain.ProjectRun

/-! The stage procedure at a fixed initial layout, with an explicit
degree threshold independent of the order and of the choice of tests. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Split TotalColoring.Restore
open scoped Classical
noncomputable section

theorem early (N p : ℕ) (np : 2 ≤ N) (θ γ β : ℝ)
    (tp : 0 < θ) (gp : 0 < γ) (gl : γ ≤ 1) (area : 8 ≤ (N:ℝ)*γ)
    (bp : 0 < β) (bs : β ≤ 1) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
      [DecidableEq V] [DecidableEq E] (G : Graph V E) (D : Finset E)
      (F : SimpleGraph V) [DecidableRel F.Adj] (T : Finset (Finset V))
      (B : I → Finset E) (L Z : I → Finset V) (c : I → V → ℕ) (a : I → ℝ)
      (t r : ℕ), State G D d N 0 0 t r θ γ β → History G F d 0 θ γ →
      Tests G D T B (whole L Z) c a d N p → Pads G D T B L Z a d N →
      ∃ (n : ℕ) (M : Fin r → SimpleGraph V) (b : V → ℕ),
        0 < n ∧ n ≤ 2*ticks d+1 ∧ Projected G F T L Z a M b d N n γ := by
  obtain ⟨D₀,go⟩ := schedule N p np θ γ β tp gp gl area bp bs
  refine ⟨D₀,?_⟩
  intro d hd V E I _ _ _ _ _ G D F _ T B L Z c a t r st hist tests pads
  obtain ⟨j,sch⟩ := go d hd
  let _ : NeZero d := ⟨sch.plan.w.dp.ne'⟩
  have start : State G D d N j 0 t r θ γ β :=
    ⟨by simpa using (show r ≤ d from st.width.trans st.td),st.width,st.stop,st.td,
      st.even,st.reg,st.mu,st.gap,st.used⟩
  obtain ⟨n,np',lim,run⟩ := iterate sch r G D F T B L Z c a start hist tests pads
  have bound := sch.plan.w.stages (n-1) (lim.trans (st.width.trans st.td))
  obtain ⟨M,b,project⟩ := run.project gp (fun i => (tests.param i).1) (fun i => pads.sep i i) hist.1
  exact ⟨n,M,b,np',by omega,project⟩

end
end MultiTotal.Stage

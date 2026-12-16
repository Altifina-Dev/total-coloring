import MultiHolder.MenuHost
import MultiHolder.Light
import TotalColoring.FlowTail
import TotalColoring.UniformTiming

/-! The cutoff and schedule may be fixed after the initial density
and before the host, including before the walk length. -/

namespace MultiTotal.Holder

open Finset Graph TotalColoring.Selection TotalColoring.Flow
open scoped Classical
noncomputable section

def duration (z : ℝ) := MenuData.stepsAfterFirst ((z^2)^2) (Graph.gain z) + 1

structure Prices (d : ℕ) (z θ ν cap : ℝ) : Prop where
  base : TailBase z θ ν
  entry : 0 < cap
  size : Stage.MenuSize d z
  timing : MenuData.timingThreshold (z^2) ((z^2)^2) (Graph.gain z) ≤ d
  tail : ∀ {P Z C : Type} [Fintype P] [DecidableEq P]
        [DecidableEq Z] [Fintype C] [DecidableEq C] (W : VacancyData P Z C (duration z)),
        W.degree = d → W.epsilon = (z^2)^2 → W.gamma = Graph.gain z →
        ∃ L δ E m H : ℝ, W.TailNumbers cap θ ν (100*z) L δ E m H

theorem prices {z θ ν : ℝ} (h : TailBase z θ ν) :
    ∃ b : ℝ, 0 < b ∧ ∀ cap : ℝ, 0 < cap → cap ≤ b →
      ∃ D : ℕ, ∀ d ≥ D, Prices d z θ ν cap := by
  obtain ⟨b,bp,go⟩ := h.entries (duration z)
  obtain ⟨A,big⟩ := Stage.menu_size z h.wp
  refine ⟨b,bp,?_⟩
  intro cap cp small
  obtain ⟨B,tail⟩ := go cap cp small
  refine ⟨max (max A B) (MenuData.timingThreshold (z^2) ((z^2)^2) (Graph.gain z)),?_⟩
  intro d hd
  refine ⟨h,cp,big d (by omega),by omega,?_⟩
  intro P Z C _ _ _ _ _ W degree eps gamma
  exact tail d (by omega) W degree eps (by rw [gamma]; unfold Graph.gain; norm_num)

variable {V Y : Type} [Fintype V] [Fintype Y] [DecidableEq Y] {S : Finset Y}
    {d r m : ℕ} {z θ ν cap τ B : ℝ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {O : Finset V} {A : Finset (Finset V)} {j : V ↪ Y}
    {D : TotalColoring.Oriented.System (Fin r) S m (cap/d) τ}

set_option maxHeartbeats 1400000 in
theorem Prices.schedule (p : Prices d z θ ν cap)
    (link : D.Multilink G O A j z θ B)
    (pal : (1-Graph.gain z/4)*d ≤ r) (rd : r ≤ d) :
    ∃ T : (D.multiMenu link).Parameters (duration z),
      T.epsilon = (z^2)^2 ∧ T.gamma = Graph.gain z ∧
      (D.multiProcess link T).SmallSteps ∧
      (∑ i, T.sigma i) * Fintype.card (Fin r) / d = 1 - T.epsilon / 8 ∧
      ∃ L δ E m H : ℝ, (D.multiProcess link T).TailNumbers cap θ ν (100*z) L δ E m H := by
  have zp := p.base.wp
  have gp : 0 < Graph.gain z := by unfold Graph.gain; positivity
  have low : (1-Graph.gain z/2)*d ≤ (Fintype.card (Fin r) : ℝ) := by
    rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right (show 1-Graph.gain z/2 ≤ 1-Graph.gain z/4 by linarith only [gp]) (Nat.cast_nonneg _)).trans pal
  have high : Fintype.card (Fin r) ≤ d := by rwa [Fintype.card_fin]
  have small : (z^2)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (sq_nonneg z) p.base.small 2
  obtain ⟨T,eq,eg,steps,last⟩ := (D.multiMenu link).uniform_schedule
    (by change 0 < z^2; positivity) p.base.small (by positivity) small
    (show Graph.gain z = z^2 / 10000000000000 by unfold Graph.gain; norm_num) (Nat.cast_le.mpr p.timing) low (Nat.cast_le.mpr high)
  exact ⟨T,eq,eg,steps,last,p.tail (D.multiProcess link T) rfl eq eg⟩

end
end MultiTotal.Holder

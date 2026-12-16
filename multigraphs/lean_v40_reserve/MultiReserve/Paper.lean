import MultiReserve.Choice
import MultiReserve.Selected
import MultiReserve.Scale

/-! The two reserves on the common extraction from Theorems 5.1–5.3.
The time in the flow estimate can be chosen after the density gap.
All thresholds are independent of the order of the graph. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host Selection Protect TotalColoring.Reserve Walk
open scoped Classical
noncomputable section

namespace Extraction

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} (X : G.Extraction D n N J α r a β γ)

def ReserveHost (c : Cutoffs N n) (j : ℕ) (θ η ε : ℝ) : Prop :=
  let P := X.later.hostParts (X.later.tests c) X.bound X.positive X.first
  ∃ (B : G.PadGraphs P N D) (_pads : ∀ i, PadSpec N D (G.padDemand P N D i) (B i)),
    (∀ v, (G.padHost P B).deg v = D) ∧ (G.padHost P B).mu ≤ 2 ∧
    (G.padHost P B).HostGap D N β ∧ (G.padHost P B).HostLaw D N ∧
    Stage.Chosen G P B j c.θ η θ ε

end Extraction

set_option maxHeartbeats 1600000 in
theorem reserve_host {n N : ℕ} (hn : 0 < n) (hN : 3 ≤ N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) (c : Cutoffs N n)
    (r a γ lam₀ θ : ℝ) (gp : 10 < γ * n) (rp : 0 < r) (scale : 160 * r ≤ a)
    (small : a ≤ 1 / 10000) (lam : c.lam ≤ a / 4) (width : 100 * r ≤ c.ρ)
    (cost : 3 * rate N n ≤ 100 * r) (hl : 0 < lam₀) (tiny : 100 * r ≤ lam₀ ^ 3 / 100)
    (beta : r ^ 2 ≤ lam₀) (j p : ℕ) (hj : 2 ≤ j) (hp : 1 ≤ p)
    (ht : 0 < θ) (ts : θ ≤ 1) (up : 0 < c.θ)
    (area : 8 ≤ (N:ℝ)*(4*share j)) (upper : 4*share j ≤ 1)
    (thin : 4*θ+13*c.θ < 1/(N:ℝ))
    (reserve : 24*(3*rate N n)/(θ*(4*share j)) ≤ 1/(N:ℝ))
    (ε : ℝ) (ep : 0 < ε) (room : 4*(3*rate N n) ≤ ε) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ ∀ (L : ℝ) (h : ℕ), ∃ D₀ : ℕ,
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]
        (D : ℕ), D₀ ≤ D → (∀ v, G.deg v = D) → G.mu ≤ 2 →
        ∃ X : G.Extraction D n N J α r a β γ, X.Conclusions c lam₀ ∧
          X.ReserveHost c j θ (3*rate N n) ε ∧
          ∀ u : ℝ, |u - (4*share j) / 4 * D| ≤ 3 →
            SmallLoss D h (4*share j) L θ ((Real.log D)^2)
              (2*10^8*(D:ℝ)^((1:ℝ)/3)) (2*(Real.log D)^2) u := by
  obtain ⟨J,jmin,β,bp,bs,A,extract⟩ :=
    theorem_5_3 hn hN α pos c r a γ lam₀ θ gp rp scale small lam width cost hl tiny beta
      j p hj hp ht ts up area upper thin reserve
  refine ⟨J,jmin,β,bp,bs,?_⟩
  intro L h
  have g : 0 < 4*share j := by unfold share; positivity
  have np : 0 < N := by omega
  have et : 0 < 3*rate N n := by unfold rate; positivity
  have sm : 13*(3*rate N n) ≤ 1 := by linarith only [cost,scale,small]
  obtain ⟨B,sc⟩ := Walk.reserve_scale g upper (Nat.cast_nonneg N) et sm ht L h
  refine ⟨max 4 (max A B),?_⟩
  intro V E _ _ G _ D hd reg mu
  obtain ⟨four,large⟩ := max_le_iff.mp hd
  obtain ⟨da,db⟩ := max_le_iff.mp large
  obtain ⟨X,concl,good⟩ := extract G D da reg mu
  obtain ⟨bounds,geom,ne⟩ := X.selected_bounds c concl reg mu four width small
  obtain ⟨Q,pads,host,hm,gap,law,lab,_,prior⟩ := good
  let _ : NeZero D := ⟨X.positive.ne'⟩
  refine ⟨X,concl,⟨Q,pads,host,hm,gap,law,?_⟩,fun u hu => (sc D db u hu).2.2.2⟩
  refine Stage.choose_reserve G _ Q pads prior bounds geom reg ne mu hm ht ts ep ?_ ?_
  · rw [div_le_iff₀ ep]
    exact (mul_le_mul_of_nonneg_right room (Nat.cast_nonneg D)).trans_eq (mul_comm _ _)
  · intro u hu
    obtain ⟨a,b,c,_⟩ := sc D db u hu
    exact ⟨a,b,c⟩

end
end MultiTotal.Graph

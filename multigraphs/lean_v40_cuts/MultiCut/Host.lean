import MultiCut.Returns

/-! A common extraction, dyadic split, recoloring and path distributions.
First choose the budget for the return test. Its time horizon may
depend on the density gap obtained from the extraction. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host Selection Protect TotalColoring.Reserve Walk
open scoped Classical
noncomputable section

set_option maxHeartbeats 3200000 in
theorem route_host {n N : ℕ} (hn : 0 < n) (hN : 3 ≤ N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) (c : Cutoffs N n)
    (r a γ lam₀ θ : ℝ) (gp : 10 < γ * n) (rp : 0 < r) (scale : 160 * r ≤ a)
    (small : a ≤ 1 / 10000) (lam : c.lam ≤ a / 4) (width : 100 * r ≤ c.ρ)
    (cost : 3 * rate N n ≤ 100 * r) (hl : 0 < lam₀) (tiny : 100 * r ≤ lam₀ ^ 3 / 100)
    (beta : r ^ 2 ≤ lam₀) (j p : ℕ) (hj : 2 ≤ j) (hp : 1 ≤ p)
    (ht : 0 < θ) (ts : θ ≤ 1) (up : 0 < c.θ)
    (area : 8 ≤ (N:ℝ)*(4*share j)) (upper : 4*share j ≤ 1/4)
    (thin : 4*θ+13*c.θ < 1/(N:ℝ))
    (reserve : 24*(3*rate N n)/(θ*(4*share j)) ≤ 1/(N:ℝ))
    (ε : ℝ) (ep : 0 < ε) (room : 72*(3*rate N n) ≤ ε) (sm : 1000*(3*rate N n) ≤ 1)
    (L b t₀ : ℝ) (lp : 0 < L) (np : 0 < b) (tp : 0 < t₀) (qp : 0 < γ)
    (window : 1.9 * b ≤ N) (enough : 4 / t₀ ≤ b)
    (fit : ∀ x : ℝ, 0 < x → x ≤ 1/2 → 2.5 * (γ*x/100) ≤ 0.9 * b)
    (budget : t₀ + 2 * (100 / (4*share j)) ^ 2 * γ + 600 * b * ε / (4*share j) ≤ 1 / L)
    (size : 10 * (1+L) * (20 + 30/(4*share j)) / (4*share j) ≤ N) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ m l : ℕ,
      4*share j*D ≤ ((2^m:ℕ):ℝ) ∧ (∀ i : ℕ, 4*share j*D ≤ ((2^i:ℕ):ℝ) → m ≤ i) ∧
      ((2^m:ℕ):ℝ) < 2*(4*share j)*D ∧ l+2^m=D+2 ∧ l ≤ D ∧ D ≤ 2*l ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj],
        (∀ v, G.deg v = D) → G.mu ≤ 2 →
        ∃ X : G.Extraction D n N J α r a β γ, X.Conclusions c lam₀ ∧
          X.RoutedHost c j l (Stage.routingTime (4*share j) b t₀ γ β) θ (3*rate N n) ε L := by
  have pn : 0 < N := by omega
  have et : 0 < 3*rate N n := by unfold rate; positivity
  obtain ⟨J,jmin,β,bp,bs,go⟩ :=
    reserve_host hn hN α pos c r a γ lam₀ θ gp rp scale small lam width cost hl tiny beta
      j p hj hp ht ts up area (by linarith only [upper]) thin reserve ε ep
        (by linarith only [et,room])
  let h := Stage.routingTime (4*share j) b t₀ γ β
  obtain ⟨A,host⟩ := go L h
  obtain ⟨B,power⟩ := Stage.power_choice j upper ep et room
  have wp : 0 < share j := by unfold share; positivity
  have bp' : 0 < γ*β/100 := by positivity
  obtain ⟨C,err⟩ := Filter.eventually_atTop.1
    (Stage.cut_error_scale np bp' wp ht (by positivity : 0 < 4*share j))
  refine ⟨J,jmin,β,bp,bs,max A (max B C),?_⟩
  intro D hd
  obtain ⟨da,dbc⟩ := max_le_iff.mp hd
  obtain ⟨db,dc⟩ := max_le_iff.mp dbc
  obtain ⟨m,l,lo,least,hi,split,rd,half,choose⟩ := power D db
  refine ⟨m,l,lo,least,hi,split,rd,half,?_⟩
  intro V E _ _ G _ reg mu
  obtain ⟨X,concl,⟨Q,pads,regQ,muQ,gap,law,chosen⟩,loss⟩ := host G D da reg mu
  have counts := choose G _ (h := h) Q chosen lp (by unfold h Stage.routingTime duration; omega) size loss
  refine ⟨X,concl,Q,pads,regQ,muQ,gap,law,?_⟩
  exact Stage.routed G _ Q qp bp bs regQ (X.whole_density (X.later.tests c))
    window (err D dc) (fit β bp bs) sm tp enough lp ep budget counts

end
end MultiTotal.Graph

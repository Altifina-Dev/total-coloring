import MultiPath.Families
import MultiPath.Scale

/-! A common recoloring with ordinary transfer distributions
and a weighted stopped path system. The time horizons are chosen
before the degree threshold. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host Selection Protect TotalColoring.Reserve Walk
open scoped Classical
noncomputable section

set_option maxHeartbeats 4200000 in
theorem path_host {n N : ℕ} (hn : 0 < n) (hN : 3 ≤ N)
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
    (size : 10 * (1+L) * (20 + 30/(4*share j)) / (4*share j) ≤ N)
    (z τ cap ξ H : ℝ) (zp : 0 < z) (zl : z ≤ 1) (tau : 0 < τ)
    (cp : 0 < cap) (xp : 0 < ξ) (xs : 2 ≤ ξ * b)
    (base : 10 * H * ξ ≤ cap) (mass : 10 * H * γ * (100 / (4*share j)) ≤ τ)
    (occ : 40 * b * (3*rate N n) < γ / 4) (core : 4 * (3*rate N n) ≤ 0.49 * z)
    (tail : ∀ s : ℝ, 0 < s → ∃ (σ : ℝ) (m : ℕ),
      0 < σ ∧ σ ≤ 1 ∧ σ ≤ s ∧ σ * m ≤ H ∧ 2 * σ + (1 - σ * z) ^ (m+2) ≤ τ / 2) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ ∃ M D₀ : ℕ, ∀ D ≥ D₀, ∃ m l : ℕ,
      4*share j*D ≤ ((2^m:ℕ):ℝ) ∧ (∀ i : ℕ, 4*share j*D ≤ ((2^i:ℕ):ℝ) → m ≤ i) ∧
      ((2^m:ℕ):ℝ) < 2*(4*share j)*D ∧ l+2^m=D+2 ∧ l ≤ D ∧ D ≤ 2*l ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj],
        (∀ v, G.deg v = D) → G.mu ≤ 2 →
        ∃ X : G.Extraction D n N J α r a β γ, X.Conclusions c lam₀ ∧
          X.PathHost c j l (Stage.routingTime (4*share j) b t₀ γ β) M θ (3*rate N n) ε L z cap τ := by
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
  obtain ⟨σ,v,M,stop⟩ := stop_scale (by positivity : 0 < 4*share j) ht np qp bp'
    xp cp tau zp zl sm (fit β bp bs) occ core xs base mass tail
  obtain ⟨E₀,st⟩ := Filter.eventually_atTop.1 stop
  obtain ⟨E₁,large⟩ := TotalColoring.Restore.scale_powers 2 le_rfl
  obtain ⟨E₂,big⟩ := exists_nat_gt (2 / (3*rate N n))
  refine ⟨J,jmin,β,bp,bs,M,max (max A (max B C)) (max E₀ (max E₁ E₂)),?_⟩
  intro D hd
  obtain ⟨⟨da,db,dc⟩,d₀,d₁,d₂⟩ :=
    (show (A ≤ D ∧ B ≤ D ∧ C ≤ D) ∧ E₀ ≤ D ∧ E₁ ≤ D ∧ E₂ ≤ D by omega)
  have two : 2 ≤ 3*rate N n * D := (div_le_iff₀' et).mp (big.le.trans (Nat.cast_le.mpr d₂))
  have sz : 9 * (4 * (3*rate N n) * D / ε) + Stage.allowance D ≤ D := by
    obtain ⟨_,_,_,_,limit,_⟩ := large D d₁
    have mass : 4 * (3*rate N n) * D / ε ≤ (D:ℝ) / 18 := by
      rw [div_le_iff₀ ep]
      linarith only [mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α := ℝ) D)]
    change 9 * _ + (D:ℝ)^((4:ℝ)/5) ≤ _
    linarith only [limit, mass]
  obtain ⟨m,l,lo,least,hi,split,rd,half,choose⟩ := power D db
  refine ⟨m,l,lo,least,hi,split,rd,half,?_⟩
  intro V E _ _ G _ reg mu
  obtain ⟨X,concl,⟨Q,pads,regQ,muQ,gap,law,chosen⟩,loss⟩ := host G D da reg mu
  have counts := choose G _ (h := h) Q chosen lp (by unfold h Stage.routingTime duration; omega) size loss
  refine ⟨X,concl,Q,pads,regQ,muQ,gap,law,?_⟩
  exact Stage.path_families G _ Q qp bp bs regQ (X.whole_density (X.later.tests c))
    window (err D dc) (fit β bp bs) sm tp enough lp ep budget half two sz size loss (st D d₀) counts

end
end MultiTotal.Graph

import MultiBalance.Scale

/-! A joint threshold for an actual early palette. The selection of
the two powers of two is independent of every input graph. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

theorem balanced_powers (p : ℕ) (hp : 1 ≤ p) (γ γ₀ : ℝ)
    (gp : 0 < γ) (gl : γ ≤ 1) (pos₀ : 0 < γ₀) (α : ℕ → ℝ)
    (pos : ∀ i, 3 ≤ i → 0 < α i) :
    ∃ j N₀ : ℕ, 2 ≤ j ∧ γ/32 < 4*share j ∧ 4*share j < γ/8 ∧
      ∀ N ≥ N₀, ∀ θ : ℝ, 0 < θ → 4*θ < 1/(N:ℝ) →
        ∃ (n : ℕ) (z : ℝ) (c : Cutoffs N n), 0 < n ∧ 0 < z ∧ 10 < γ₀*n ∧
        ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ D₀ : ℕ,
          ∀ D ≥ D₀, ∃ k r : ℕ,
            4*share j*D ≤ ((2^k:ℕ):ℝ) ∧
            (∀ m : ℕ, 4*share j*D ≤ ((2^m:ℕ):ℝ) → k ≤ m) ∧
            ((2^k:ℕ):ℝ) < 2*(4*share j)*D ∧ r+2^k=D+2 ∧
            (1-γ/4)*D ≤ r ∧ r ≤ D ∧ D ≤ 2*r ∧
            ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
              [DecidableRel G.underlying.Adj], (∀ v, G.deg v = D) → G.mu ≤ 2 →
              ∃ X : G.Extraction D n N J α z (1/10000) β γ₀, X.Conclusions c θ ∧
                X.BalanceHost c (c.θ*(4*share j)) j p θ (3*rate N n) := by
  obtain ⟨j,hj,low,high⟩ := Stage.dyadic_fraction γ gp gl
  have g : 0 < 4*share j := by linarith only [gp,low]
  obtain ⟨A,hA⟩ := exists_nat_gt (8/(4*share j))
  obtain ⟨B,hB⟩ := Stage.late_power g (by linarith only [high,gl])
  refine ⟨j,max 3 A,hj,low,high,?_⟩
  intro N hN θ tp ts
  obtain ⟨hn,ha⟩ := max_le_iff.mp hN
  have area := (div_lt_iff₀ g).mp (hA.trans_le (Nat.cast_le.mpr ha))
  obtain ⟨n,z,c,nn,zp,ng,_,_,J,jmin,β,bp,bs,C,hC⟩ :=
    balance_parameters N j p hn hj hp area.le (by linarith only [high,gl]) γ₀ θ pos₀ tp ts α pos
  refine ⟨n,z,c,nn,zp,ng,J,jmin,β,bp,bs,max B C,?_⟩
  intro D hd
  obtain ⟨hb,hc⟩ := max_le_iff.mp hd
  obtain ⟨k,r,fit,least,lt,split,rd,half⟩ := hB D hb
  refine ⟨k,r,fit,least,lt,split,?_,rd,half,fun G => hC G D hc⟩
  have eq : (r:ℝ) + ((2^k:ℕ):ℝ) = D + 2 := by exact_mod_cast split
  linarith only [lt,eq,mul_le_mul_of_nonneg_right high.le (Nat.cast_nonneg (α := ℝ) D)]

end
end MultiTotal.Graph

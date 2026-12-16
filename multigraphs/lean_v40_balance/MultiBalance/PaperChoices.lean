import MultiBalance.Hierarchy
import MultiBalance.PaperBalance

/-! Theorem 5.3 with the early parameters of Section 5.
Here z is the square root of the first density parameter. The gap β
given by the extraction is a different constant. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

def gain (z : ℝ) := z^2/10^13

def weightThreshold (z : ℝ) := 1/(Real.log (1/z^2))^8

theorem paper_choices (p : ℕ) (hp : 1 ≤ p) (z a ρ : ℝ) (zp : 0 < z)
    (tiny : a ≤ 1/10000) (width : 100*z ≤ ρ) (narrow : ρ ≤ a/400)
    (hl : 0 < weightThreshold z) (cube : 100*z ≤ (weightThreshold z)^3/100)
    (sq : z^2 ≤ weightThreshold z) :
    ∃ j N₀ : ℕ, 2 ≤ j ∧ gain z/32 < 4*share j ∧ 4*share j < gain z/8 ∧
      ∀ N ≥ N₀, ∀ θ₁ γ₀ : ℝ, 0 < γ₀ → 0 < θ₁ →
        θ₁ ≤ protectionRate N/100 → θ₁ ≤ ρ/100 →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ c : Cutoffs N n, c.lam = a/4 ∧ c.ρ = ρ ∧ c.θ = θ₁ ∧
        ∀ α : ℕ → ℝ, (∀ i, 3 ≤ i → 0 < α i) →
        ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ D₀ : ℕ,
          ∀ D ≥ D₀, ∃ k r : ℕ,
            4*share j*D ≤ ((2^k:ℕ):ℝ) ∧
            (∀ m : ℕ, 4*share j*D ≤ ((2^m:ℕ):ℝ) → k ≤ m) ∧
            ((2^k:ℕ):ℝ) < 2*(4*share j)*D ∧ r+2^k=D+2 ∧
            (1-gain z/4)*D ≤ r ∧ r ≤ D ∧ D ≤ 2*r ∧
            ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
              [DecidableRel G.underlying.Adj], (∀ v, G.deg v = D) → G.mu ≤ 2 →
              ∃ X : G.Extraction D n N J α z a β γ₀, X.Conclusions c (weightThreshold z) ∧
                X.BalanceHost c (c.θ*(4*share j)) j p (protectionRate N) (3*rate N n) := by
  have gp : 0 < gain z := by unfold gain; positivity
  have gl : gain z ≤ 1 := by
    have le : z ≤ 1 := by linarith only [width,narrow,tiny]
    have zz := pow_le_pow_left₀ zp.le le 2
    unfold gain
    linarith only [zz]
  obtain ⟨j,hj,low,high⟩ := Stage.dyadic_fraction (gain z) gp gl
  have g : 0 < 4*share j := by linarith only [gp,low]
  obtain ⟨A,hA⟩ := exists_nat_gt (8/(4*share j))
  obtain ⟨B,hB⟩ := Stage.late_power g (by linarith only [high,gl])
  refine ⟨j,max 3 A,hj,low,high,?_⟩
  intro N hN θ₁ γ₀ gp₀ cp cs cr
  obtain ⟨hn,ha⟩ := max_le_iff.mp hN
  have area := (div_lt_iff₀ g).mp (hA.trans_le (Nat.cast_le.mpr ha))
  obtain ⟨n₀,hc⟩ := paper_cutoffs z a ρ θ₁ (4*share j) γ₀ N zp tiny width narrow
    hn g gp₀ cp cs cr
  refine ⟨n₀,?_⟩
  intro n hn'
  obtain ⟨c,lam,rho,theta,pn,ng,cost,pp,ps,thin,budget⟩ := hc n hn'
  refine ⟨c,lam,rho,theta,?_⟩
  intro α pos
  obtain ⟨J,jmin,β,bp,bs,C,hC⟩ :=
    theorem_5_3 pn hn α pos c z a γ₀ (weightThreshold z) (protectionRate N)
      ng zp (by linarith only [narrow,width,zp]) tiny lam.le (by rw [rho]; exact width)
      cost hl cube sq j p hj hp pp ps (by rw [theta]; exact cp) area.le
      (by linarith only [high,gl]) thin budget
  refine ⟨J,jmin,β,bp,bs,max B C,?_⟩
  intro D hd
  obtain ⟨hb,hc⟩ := max_le_iff.mp hd
  obtain ⟨k,r,fit,least,lt,split,rd,half⟩ := hB D hb
  refine ⟨k,r,fit,least,lt,split,?_,rd,half,fun G => hC G D hc⟩
  have eq : (r:ℝ) + ((2^k:ℕ):ℝ) = D + 2 := by exact_mod_cast split
  linarith only [lt,eq,mul_le_mul_of_nonneg_right high.le (Nat.cast_nonneg (α := ℝ) D)]

end
end MultiTotal.Graph

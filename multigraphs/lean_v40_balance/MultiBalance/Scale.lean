import MultiBalance.PaperBalance
import MultiMain.Dyadic

/-! The numerical hypotheses on the extraction and the early
recoloring admit a simultaneous choice, for any permitted fraction
and protection parameter. This result uses the exact value 3N/n. -/

namespace MultiTotal.Graph

open Finset Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

theorem balance_parameters (N j p : ℕ) (hN : 3 ≤ N) (hj : 2 ≤ j) (hp : 1 ≤ p)
    (area : 8 ≤ (N:ℝ)*(4*share j)) (upper : 4*share j ≤ 1)
    (γ θ : ℝ) (gp : 0 < γ) (tp : 0 < θ) (ts : 4*θ < 1/(N:ℝ))
    (α : ℕ → ℝ) (pos : ∀ i, 3 ≤ i → 0 < α i) :
    ∃ (n : ℕ) (r : ℝ) (c : Cutoffs N n), 0 < n ∧ 0 < r ∧ 10 < γ*n ∧
      4*θ + 13*c.θ < 1/(N:ℝ) ∧ 24*(3*rate N n)/(θ*(4*share j)) ≤ 1/(N:ℝ) ∧
      ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ ∃ D₀ : ℕ,
        ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) [DecidableRel G.underlying.Adj]
          (D : ℕ), D₀ ≤ D → (∀ v, G.deg v = D) → G.mu ≤ 2 →
          ∃ X : G.Extraction D n N J α r (1/10000) β γ, X.Conclusions c θ ∧
            X.BalanceHost c (c.θ*(4*share j)) j p θ (3*rate N n) := by
  have np : 0 < N := by omega
  let z := θ*(4*share j)
  have zp : 0 < z := by unfold z share; positivity
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from np)
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) n1
  have one : θ ≤ 1 := by linarith only [ts,inv]
  let r := min (1/4000000) (min (θ^3/10000)
    (min (z/(200*N)) ((1/(N:ℝ) - 4*θ)/100)))
  have rp : 0 < r := by
    have := sub_pos.mpr ts
    unfold r
    positivity
  have small : r ≤ 1/4000000 := min_le_left _ _
  have cube : r ≤ θ^3/10000 := (min_le_right _ _).trans (min_le_left _ _)
  have extra : r ≤ min (z/(200*N)) ((1/(N:ℝ) - 4*θ)/100) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have near := (le_div_iff₀ (by positivity : 0 < 200*(N:ℝ))).mp (extra.trans (min_le_left _ _))
  have gap := extra.trans (min_le_right _ _)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (10/γ) ((N:ℝ)/r))
  have ng := (div_lt_iff₀ gp).mp ((le_max_left _ _).trans_lt hn)
  have nr := (div_lt_iff₀ rp).mp ((le_max_right _ _).trans_lt hn)
  have pn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    norm_num [this] at ng
  have rate_le : rate N n ≤ r := by
    rw [rate,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    linarith only [nr]
  have loss : 1/(n:ℝ) ≤ rate N n :=
    le_mul_of_one_le_left (by positivity) n1
  let c : Cutoffs N n :=
    ⟨100*r,100*r,4*r,by linarith,by linarith,by linarith,le_rfl,by linarith,by linarith⟩
  have square : r^2 ≤ θ := by
    have pow : θ^3 ≤ θ := by
      nlinarith [mul_nonneg tp.le (sub_nonneg.mpr one),
        mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr one)]
    nlinarith only [pow,cube,small,rp]
  have thin : 4*θ + 13*c.θ < 1/(N:ℝ) := by
    change 4*θ + 13*(4*r) < 1/(N:ℝ)
    linarith only [gap,rp]
  have budget : 24*(3*rate N n)/(θ*(4*share j)) ≤ 1/(N:ℝ) := by
    rw [div_le_div_iff₀ zp (by positivity : 0 < (N:ℝ))]
    nlinarith only [near,rp,n1,mul_le_mul_of_nonneg_right rate_le (Nat.cast_nonneg (α := ℝ) N)]
  have cp : 0 < c.θ := by change 0 < 4*r; positivity
  refine ⟨n,r,c,pn,rp,by linarith only [ng],thin,budget,?_⟩
  exact theorem_5_3 pn hN α pos c r (1/10000) γ θ θ (by linarith only [ng]) rp
    (by linarith only [small]) le_rfl (by change 100*r ≤ 1/10000/4; linarith only [small]) le_rfl
    (by linarith only [rate_le,rp]) tp (by linarith only [cube]) square
    j p hj hp tp one cp area upper thin budget

end
end MultiTotal.Graph

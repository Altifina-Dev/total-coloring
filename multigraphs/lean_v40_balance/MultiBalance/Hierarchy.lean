import MultiMain.Dyadic

/-! Numerical choices in the order used in Section 5.
Keep the input values of the core and weight thresholds. In particular
the protection threshold does not have to equal the weight threshold.
The lower bound on n may be increased after all other choices. -/

namespace MultiTotal.Graph

open Selection TotalColoring.Reserve
open scoped Classical
noncomputable section

def protectionRate (N : ℕ) := 1/(10^5 * (N:ℝ)^2)

theorem paper_cutoffs (z a ρ θ₁ t γ₀ : ℝ) (N : ℕ)
    (zp : 0 < z) (tiny : a ≤ 1/10000) (width : 100*z ≤ ρ) (narrow : ρ ≤ a/400)
    (hN : 3 ≤ N) (tp : 0 < t) (gp : 0 < γ₀) (cp : 0 < θ₁)
    (cs : θ₁ ≤ protectionRate N/100) (cr : θ₁ ≤ ρ/100) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ c : Cutoffs N n, c.lam = a/4 ∧ c.ρ = ρ ∧ c.θ = θ₁ ∧
      0 < n ∧ 10 < γ₀*n ∧ 3*rate N n ≤ 100*z ∧ 0 < protectionRate N ∧
      protectionRate N ≤ 1 ∧ 4*protectionRate N+13*c.θ < 1/(N:ℝ) ∧
      24*(3*rate N n)/(protectionRate N*t) ≤ 1/(N:ℝ) := by
  have np : 0 < N := by omega
  have one : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have pp : 0 < protectionRate N := by unfold protectionRate; positivity
  have ps : 100 * protectionRate N < 1/(N:ℝ) := by
    unfold protectionRate
    rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [one,mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α := ℝ) N)]
  have up : protectionRate N ≤ 1 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) one
    linarith only [this,ps]
  let b := min z (min (θ₁/4) (protectionRate N*t/(72*N)))
  have bp : 0 < b := by unfold b; positivity
  obtain ⟨n₀,h⟩ := exists_nat_gt (max (10/γ₀) ((N:ℝ)/b))
  refine ⟨n₀,?_⟩
  intro n hn
  have big := h.trans_le (Nat.cast_le.mpr hn)
  have ng := (div_lt_iff₀ gp).mp ((le_max_left _ _).trans_lt big)
  have nr := (div_lt_iff₀ bp).mp ((le_max_right _ _).trans_lt big)
  have pn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    norm_num [this] at ng
  have rt : rate N n ≤ b := by
    rw [rate,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    linarith only [nr]
  obtain ⟨az,rest⟩ := le_min_iff.mp rt
  obtain ⟨tc,tail⟩ := le_min_iff.mp rest
  have loss : 1/(n:ℝ) ≤ rate N n := le_mul_of_one_le_left (by positivity) one
  let c : Cutoffs N n :=
    ⟨ρ,a/4,θ₁,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  refine ⟨c,rfl,rfl,rfl,pn,by linarith,by linarith,pp,up,?_,?_⟩
  · change 4*protectionRate N+13*θ₁ < 1/(N:ℝ)
    linarith only [ps,cs,pp]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [(le_div_iff₀ (by positivity : 0 < 72*(N:ℝ))).mp tail]

end
end MultiTotal.Graph

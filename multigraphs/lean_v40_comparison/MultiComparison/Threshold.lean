import MultiFactors.Stage

/-! A uniform degree threshold for the numerical margins of the
fixed host and all stages, including the initial matching when
the degree is odd. -/

namespace MultiTotal.Division.Frame

open Real

private theorem fifth_le {d : ℝ} (dp : 0 < d) (lg : 6^6 ≤ log d) : (log d)^5 ≤ d := by
  have lp : 0 < log d := by linarith only [lg]
  calc
    _ ≤ (log d/6)^6 := by
      linarith only [mul_le_mul_of_nonneg_right lg (pow_nonneg lp.le 5)]
    _ ≤ exp (log d/6)^6 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith only [add_one_le_exp (log d/6)]
    _ = d := by
      rw [← exp_nat_mul,show ((6:ℕ):ℝ)*(log d/6) = log d by push_cast; ring,exp_log dp]

theorem basic_threshold {μ N : ℕ} {g b η θ z : ℝ}
    (mp : 0 < μ) (np : 0 < N) (gp : 0 < g)
    (room : b+2*η < 1/(2*(μ:ℝ)))
    (cap : 8*θ < min 0.005 (1/(20*(μ:ℝ))/2)) (bags : 2*z < 3/(32*(μ:ℝ))) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, let ε := 1/Real.log (D:ℝ)
      0 < D ∧ 0 ≤ ε ∧ 2*ε ≤ g ∧ 2*ε/g ≤ 1/(20*(μ:ℝ)) ∧ 80*(μ:ℝ)*ε ≤ 1 ∧
      ε ≤ 0.01 ∧ 1/((N*D:ℕ):ℝ)+ε ≤ 1/(100*(μ:ℝ)) ∧
      b+ε+2*η ≤ 1/(2*(μ:ℝ)) ∧ 8*θ+ε ≤ min 0.005 (1/(20*(μ:ℝ))/2) ∧
      (μ:ℝ) ≤ g*(Real.log D)^5 ∧ 2*z+tolerance D ≤ 3/(32*(μ:ℝ)) ∧
      (Real.log D)^5 ≤ D := by
  let c := min (g/2) (min (g/(40*(μ:ℝ))) (min (1/(200*(μ:ℝ)))
    (min (1/(2*(μ:ℝ))-(b+2*η))
      (min (min 0.005 (1/(20*(μ:ℝ))/2) - 8*θ) (3/(32*(μ:ℝ))-2*z)))))
  have cp : 0 < c := by
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (sub_pos.mpr room) (lt_min (sub_pos.mpr cap) (sub_pos.mpr bags)))))
  let r := max (6^6) (max ((μ:ℝ)/g) (1/c))
  obtain ⟨D₀,big⟩ := exists_nat_ge (Real.exp r)
  refine ⟨D₀, fun D hd => ?_⟩
  have ed : Real.exp r ≤ D := big.trans (Nat.cast_le.mpr hd)
  have dp := (Real.exp_pos r).trans_le ed
  have bound : r ≤ Real.log D := by
    apply Real.exp_le_exp.mp
    rwa [Real.exp_log dp]
  obtain ⟨lg,rest⟩ := max_le_iff.mp bound
  obtain ⟨k,small⟩ := max_le_iff.mp rest
  have one : 1 ≤ Real.log D := by linarith only [lg]
  have lp := zero_lt_one.trans_le one
  let ε := 1/Real.log D
  have en : 0 ≤ ε := by unfold ε; positivity
  have low : ε ≤ c := by
    rw [div_le_iff₀ cp,mul_comm] at small
    exact (div_le_iff₀ lp).mpr small
  obtain ⟨half,h₁⟩ := le_min_iff.mp low
  obtain ⟨loss,h₂⟩ := le_min_iff.mp h₁
  obtain ⟨copies,h₃⟩ := le_min_iff.mp h₂
  obtain ⟨margin,h₄⟩ := le_min_iff.mp h₃
  obtain ⟨rep,bag⟩ := le_min_iff.mp h₄
  have order : Real.log D ≤ ((N*D:ℕ):ℝ) :=
    (Real.log_le_sub_one_of_pos dp).trans ((sub_le_self _ zero_le_one).trans
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ np)))
  have charge : 1/((N*D:ℕ):ℝ) ≤ ε := one_div_le_one_div_of_le lp order
  have limit := (le_div_iff₀ (by positivity : 0 < 200*(μ:ℝ))).mp copies
  have mu : (1:ℝ) ≤ μ := by exact_mod_cast mp
  refine ⟨Nat.cast_pos.mp dp,en,?_,?_,?_,?_,?_,?_,?_,?_,?_,fifth_le dp lg⟩
  · linarith only [half]
  · rw [div_le_div_iff₀ gp (by positivity)]
    linarith only [(le_div_iff₀ (by positivity : 0 < 40*(μ:ℝ))).mp loss]
  · linarith only [limit]
  · linarith only [limit,mul_le_mul_of_nonneg_left mu en]
  · refine (add_le_add (charge.trans copies) copies).trans_eq ?_
    field_simp
    ring
  · linarith only [margin]
  · linarith only [rep]
  · rw [mul_comm,← div_le_iff₀ gp]
    exact k.trans (le_self_pow₀ one (by decide : (5:ℕ) ≠ 0))
  · have tol : tolerance D ≤ ε :=
      one_div_le_one_div_of_le lp (by linarith only [lp])
    linarith only [tol,bag]

end MultiTotal.Division.Frame

import MultiFactors.Ground

/-! A common degree threshold for the two cut comparisons.
Every denominator D, ND and k is at least log D. For the coarse
comparison we scale its absolute error by D. For the fine comparison
the limiting cost is exactly the high-vertex coefficient plus a. -/

namespace MultiTotal.Division.Frame

open Distribution Distribution.Layer
noncomputable section

private def broad (μ N j a cc : ℝ) :=
  (1.02 + 12*μ + a) + 2*(1+cc) + (3+2*j)*N

private def precise (μ j : ℝ) :=
  let m := 6*μ+5
  m + (1+(14*μ+14)) + (1+2*j+2*μ*m)*m + 2

private theorem scale_bound {b v z : ℝ} (vp : 0 < v) (zp : 0 < z) (h : b/v < z) :
    b * (1/z) < v := by
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ zp,mul_comm v]
  exact (div_lt_iff₀ vp).mp h

private theorem broad_bound {μ N j a cc D ε w : ℝ}
    (mn : 0 ≤ μ) (an : 0 ≤ a) (cn : 0 ≤ cc) (one : 1 ≤ D)
    (en : 0 ≤ ε) (room : 1 ≤ ε*D) (small : broad μ N j a cc * ε < w) :
    1.02 + 12*μ + (a + ε*(1+cc*D) + (3*ε+2*(j*ε))*(N*D)) < w*D := by
  have dp := zero_lt_one.trans_le one
  have pay := le_mul_of_one_le_right
    (show 0 ≤ 1.02+12*μ+a by positivity) room
  have cap : 1+cc*D ≤ 2*(1+cc)*D := by
    linarith only [one,mul_nonneg cn dp.le]
  unfold broad at small
  linarith only [pay,mul_le_mul_of_nonneg_left cap en,mul_lt_mul_of_pos_right small dp]

private theorem precise_bound {μ j a hc D n k ε : ℝ}
    (mn : 0 ≤ μ) (dp : 0 < D) (de : 1/D ≤ ε) (ne : 1/n ≤ ε) (ke : 1/k ≤ ε)
    (small : precise μ j * ε < 1/(8*μ) - (hc+a)) :
    let m := 6*μ+5
    (hc*D+m)/D + (a + ε*(1+(14*μ+14)) +
      (ε+2*(j*ε)+(μ*m/k+μ*m/D))*m) + 2/n ≤ 1/(8*μ) := by
  let m := 6*μ+5
  have mm : 0 ≤ m := by unfold m; positivity
  have add := add_le_add (mul_le_mul_of_nonneg_left ke (mul_nonneg mn mm))
    (mul_le_mul_of_nonneg_left de (mul_nonneg mn mm))
  have extra := mul_le_mul_of_nonneg_right add mm
  have moves := mul_le_mul_of_nonneg_left de mm
  have copies := mul_le_mul_of_nonneg_left ne (by norm_num : (0:ℝ) ≤ 2)
  change (hc*D+m)/D + (a + ε*(1+(14*μ+14)) +
      (ε+2*(j*ε)+(μ*m/k+μ*m/D))*m) + 2/n ≤ 1/(8*μ)
  change (m + (1+(14*μ+14)) + (1+2*j+2*μ*m)*m + 2)*ε < _ at small
  rw [add_div,mul_div_cancel_right₀ _ dp.ne']
  simp only [div_eq_mul_inv] at small extra moves copies ⊢
  linarith only [small,extra,moves,copies]

theorem budget_threshold {μ N j : ℕ} {a hc cc w : ℝ}
    (mp : 0 < μ) (np : 0 < N) (an : 0 ≤ a) (wp : 0 < w)
    (cn : 0 ≤ cc) (hn : 0 ≤ hc) (tiny : hc+a < 1/(8*(μ:ℝ))) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀,
      ∀ {V E J C : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
        {G : Graph V E} {p : ℕ} {P : Plan G J p} (T : Frame P C),
      T.D = D → T.μ = μ → T.n = N*D → T.a = a → T.ε = 1/Real.log D →
      T.l = j*T.ε → T.h = hc*D → T.cap = cc*D → T.wide = w*D →
      T.close = 14*(μ:ℝ)+14 →
      ∀ k : ℕ, (Real.log D)^5 ≤ k → (T.budget T.A k).Fits := by
  let gap := 1/(8*(μ:ℝ)) - (hc+a)
  have gp : 0 < gap := sub_pos.mpr tiny
  let z := max 250 (max ((j:ℝ)/0.04) (max ((μ:ℝ)*(6*μ)/0.005)
    (max (broad μ N j a cc / w) (precise μ j / gap))))
  obtain ⟨D₀,big⟩ := exists_nat_gt (Real.exp z)
  refine ⟨max 100 D₀,?_⟩
  intro D hd V E J C _ _ _ G p P T dEq mEq nEq aEq eEq lEq hEq capEq wEq cEq k low
  obtain ⟨hundred,more⟩ := max_le_iff.mp hd
  have order : D ≤ N*D := Nat.le_mul_of_pos_left _ np
  have one : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have dp := zero_lt_one.trans_le one
  have high : z < Real.log D := by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_log dp]
    exact big.trans_le (Nat.cast_le.mpr more)
  obtain ⟨two,rest⟩ := max_lt_iff.mp high
  obtain ⟨link,rest⟩ := max_lt_iff.mp rest
  obtain ⟨par,rest⟩ := max_lt_iff.mp rest
  obtain ⟨coarse,fine⟩ := max_lt_iff.mp rest
  have lg : 1 ≤ Real.log D := by linarith only [two]
  have lp := zero_lt_one.trans_le lg
  have ld := (Real.log_le_sub_one_of_pos dp).trans (sub_le_self _ zero_le_one)
  have lk : Real.log D ≤ k := (le_self_pow₀ lg (by decide : (5:ℕ) ≠ 0)).trans low
  have mn : 0 ≤ (μ:ℝ) := Nat.cast_nonneg _
  have ge : (1:ℝ) ≤ μ := by exact_mod_cast mp
  have eps : 1 / Real.log D ≤ 0.004 := by
    rw [div_le_iff₀ lp]
    linarith only [two]
  have en : 0 ≤ 1/Real.log D := by positivity
  have de := one_div_le_one_div_of_le lp ld
  have ne := one_div_le_one_div_of_le lp (ld.trans (by exact_mod_cast order :
    (D:ℝ) ≤ (N:ℝ)*D))
  have ke := one_div_le_one_div_of_le lp lk
  have ce := broad_bound mn an cn one en ((div_le_iff₀ dp).mp de)
    (scale_bound wp lp coarse)
  have fe := precise_bound (hc := hc) (a := a) mn dp de ne ke (scale_bound gp lp fine)
  have ae : a ≤ 1 := by
    have unit : 1/(8*(μ:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [ge])
    linarith only [hn,tiny,unit]
  constructor <;> simp only [Budget.change,Budget.fine,budget,copies,layer,Layer.moves,
    Layer.extra,dEq,mEq,nEq,aEq,lEq,eEq,hEq,capEq,wEq,cEq,Nat.cast_mul]
  · exact order
  · exact hundred.trans order
  · exact an
  · exact mul_nonneg (Nat.cast_nonneg _) en
  · exact (scale_bound (by norm_num : (0:ℝ) < 0.04) lp link).le
  · exact eps
  · exact eps.trans_lt (by norm_num)
  · exact ce
  · have cut := mul_le_mul_of_nonneg_right eps (by positivity : 0 ≤ 14*(μ:ℝ)+14)
    linarith only [cut,ae,eps,ge]
  · have est := mul_le_mul_of_nonneg_left ke (by positivity : 0 ≤ (μ:ℝ)*(6*μ))
    rw [← mul_div_assoc,mul_one] at est
    exact est.trans (scale_bound (by norm_num : (0:ℝ) < 0.005) lp par).le
  · exact fe

end
end MultiTotal.Division.Frame

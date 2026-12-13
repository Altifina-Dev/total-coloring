import TotalColoring.ReturnTiming

/-! Section 7. Fix the endpoint tolerance before the scale of the
cut estimate. Both walk constructions use the same order parameter m
and the same exceptional-set size e. -/

namespace TotalColoring.Host

noncomputable section

def earlyCover (τ t : ℝ) := 1 + Real.log (100/τ) / t

structure EarlyChoice (γ τ₁ τ t κ w ν l z m e : ℝ) : Prop where
  gp : 0 < γ
  gl : γ ≤ 1
  p₁ : 0 < τ₁
  tp : 0 < τ
  tl : τ ≤ 1
  fp : 0 < t
  fl : t ≤ 1
  kp : 0 < κ
  wp : 0 < w
  np : 0 < ν
  lp : 0 < l
  zp : 0 < z
  mp : 0 < m
  ep : 0 < e
  width : 1 ≤ l
  wide : 12*l ≤ m
  order : 20 * earlyCover τ t / τ₁ ≤ m
  error : e ≤ γ^2/(150*l)
  time : 200 * earlyCover τ t * e ≤ τ * γ
  exception : z ≤ γ/(45*m*l)
  unit : 1024*(6*85^4)/l ≤ 1/100
  little : 100*(1024*(6*85^4)/l) ≤ κ
  cost : 200*(1024*(6*85^4)/l) ≤ τ
  light : 64*(100*w*(1024*(6*85^4)/l)) ≤ ν

theorem early_choice {γ τ₁ τ t κ w ν : ℝ} (gp : 0 < γ) (gl : γ ≤ 1) (p₁ : 0 < τ₁)
    (tp : 0 < τ) (tl : τ ≤ 1) (fp : 0 < t) (fl : t ≤ 1) (kp : 0 < κ)
    (wp : 0 < w) (np : 0 < ν) :
    ∃ l z m e : ℝ, EarlyChoice γ τ₁ τ t κ w ν l z m e := by
  let ρ := min (1/100 : ℝ) (min (κ/100) (min (τ/200) (ν/(64*(100*w)))))
  let l := max 1 (1024*(6*85^4)/ρ)
  let C := earlyCover τ t
  let m := max (12*l) (20*C/τ₁)
  let e := min (γ^2/(150*l)) (τ*γ/(200*C))
  let z := γ/(45*m*l)
  have cp : 0 < C := by
    have pos := Real.log_nonneg ((le_div_iff₀ tp).mpr (show 1*τ ≤ 100 by linarith only [tl]))
    unfold C earlyCover
    positivity
  have rp : 0 < ρ := by unfold ρ; positivity
  have width : 1 ≤ l := le_max_left _ _
  have lp := zero_lt_one.trans_le width
  have mp : 0 < m := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have ep : 0 < e := by unfold e; positivity
  have zp : 0 < z := by unfold z; positivity
  have bound : 1024*(6*85^4)/l ≤ ρ := by
    rw [div_le_iff₀ lp, mul_comm ρ]
    exact (div_le_iff₀ rp).mp (le_max_right _ _)
  obtain ⟨unit, rest⟩ := le_min_iff.mp bound
  obtain ⟨little, last⟩ := le_min_iff.mp rest
  obtain ⟨cost, light⟩ := le_min_iff.mp last
  refine ⟨l, z, m, e, gp, gl, p₁, tp, tl, fp, fl, kp, wp, np, lp, zp, mp, ep,
    width, le_max_left _ _, le_max_right _ _, min_le_left _ _, ?_, le_rfl, unit,
    ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 200*C)).mp (min_le_right _ _)
  · linarith only [little]
  · linarith only [cost]
  · rw [le_div_iff₀ (by positivity)] at light
    linarith only [light]

end
end TotalColoring.Host

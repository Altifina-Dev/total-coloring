import MultiInputs.Scale
import MultiResidual.Growth

/-! Positive intervals for the reserve, shore and packing bounds.
The interval for η may depend on the chosen θ and b. None of the
intervals depends on the later extraction gap. -/

namespace MultiTotal.Residual

open Filter
open scoped Topology

private theorem positive_interval {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0:ℝ), P x) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 < x → x ≤ B → P x := by
  obtain ⟨r,rp,hr⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r/2,by positivity,?_⟩
  intro x xp small
  apply hr
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos xp]
  linarith only [rp,small]

private theorem linear_small (c : ℝ) {a : ℝ} (ap : 0 < a) :
    ∀ᶠ x in 𝓝 (0:ℝ), c*x < a := by
  have cont : Continuous (fun x : ℝ => c*x) := continuous_const.mul continuous_id
  exact (tendsto_order.mp (cont.tendsto 0)).2 a (by simpa using ap)

private theorem root_small (c : ℝ) {a : ℝ} (ap : 0 < a) :
    ∀ᶠ x in 𝓝 (0:ℝ), c*Real.sqrt x < a := by
  have cont : Continuous (fun x : ℝ => c*Real.sqrt x) := continuous_const.mul Real.continuous_sqrt
  exact (tendsto_order.mp (cont.tendsto 0)).2 a (by simpa using ap)

structure PackingBounds (μ j : ℕ) (n k ε z₀ z κ b : ℝ) : Prop where
  rep : 2*b ≤ 1/(10*(μ:ℝ))
  fourth : 2*b*(n/(1/(10*(μ:ℝ)))) ≤ k/4
  small : 4*b ≤ 8*(1/(10*(μ:ℝ)))*z
  eb : 4*b ≤ ε
  bound : 4*(4*b/ε) < κ*(1/(10*(μ:ℝ)))
  spare : (μ:ℝ)*(2*b) ≤ ε*(4*z₀)/2
  cost : (j:ℝ)*(3*b) < 1/(8*(μ:ℝ))/2
  room : 3*b < 1/(2*(μ:ℝ))

theorem packing_interval {μ : ℕ} (j : ℕ) (n : ℝ) {k ε z₀ z κ : ℝ}
    (mp : 0 < μ) (kp : 0 < k) (ep : 0 < ε) (zp : 0 < z₀) (sp : 0 < z) (cp : 0 < κ) :
    ∃ B : ℝ, 0 < B ∧ ∀ b : ℝ, 0 < b → b ≤ B → PackingBounds μ j n k ε z₀ z κ b := by
  apply positive_interval
  filter_upwards [linear_small 2 (a := 1/(10*(μ:ℝ))) (by positivity),
    linear_small (2*(n/(1/(10*(μ:ℝ))))) (a := k/4) (by positivity),
    linear_small 4 (a := 8*(1/(10*(μ:ℝ)))*z) (by positivity),
    linear_small 4 ep,linear_small (16/ε) (a := κ*(1/(10*(μ:ℝ)))) (by positivity),
    linear_small ((μ:ℝ)*2) (a := ε*(4*z₀)/2) (by positivity),
    linear_small ((j:ℝ)*3) (a := 1/(8*(μ:ℝ))/2) (by positivity),
    linear_small 3 (a := 1/(2*(μ:ℝ))) (by positivity)] with b rep fourth small eb bound spare cost room
  refine ⟨rep.le,?_,small.le,eb.le,?_,?_,?_,room⟩
  · rw [mul_right_comm]
    exact fourth.le
  · rwa [show 4*(4*b/ε) = 16/ε*b by ring]
  · rw [← mul_assoc]
    exact spare.le
  · rwa [← mul_assoc]

structure WidthBounds (μ : ℕ) (z₀ θ : ℝ) : Prop where
  grouped : 2*θ ≤ 0.004*z₀
  cap : 8*θ < min 0.005 (1/(20*(μ:ℝ))/2)
  tl : θ ≤ 1

theorem width_interval {μ : ℕ} {z₀ : ℝ} (mp : 0 < μ) (zp : 0 < z₀) :
    ∃ T : ℝ, 0 < T ∧ ∀ θ : ℝ, 0 < θ → θ ≤ T → WidthBounds μ z₀ θ := by
  apply positive_interval
  filter_upwards [linear_small 2 (a := 0.004*z₀) (by positivity),
    linear_small 8 (a := min 0.005 (1/(20*(μ:ℝ))/2)) (by positivity),
    linear_small 1 zero_lt_one] with θ grouped cap one
  exact ⟨grouped.le,cap,by simpa using one.le⟩

structure MassBounds (N μ j : ℕ) (z₀ θ b η : ℝ) : Prop where
  gain : 4*η/(20*z₀) < 5*b
  gap : 4*η ≤ b
  el : η ≤ 1
  room : 3*b+2*η < 1/(2*(μ:ℝ))
  light : (μ:ℝ)*(11*(j:ℝ)*μ*η) ≤ 0.01
  tiny : 11*(j:ℝ)*μ*η+j*(3*b) < 1/(8*(μ:ℝ))
  allowance : Entry.allowanceLimit μ η θ < 2*(3*b)/3
  drift : Transition.drift μ N η (20*z₀) ≤ (3*b)/6
  sqrt : 10^5*(μ:ℝ)*Real.sqrt η/θ ≤ b

theorem mass_interval (N : ℕ) {μ j : ℕ} {z₀ θ b : ℝ}
    (bp : 0 < b) (room : 3*b < 1/(2*(μ:ℝ))) (cost : (j:ℝ)*(3*b) < 1/(8*(μ:ℝ))/2) :
    ∃ E : ℝ, 0 < E ∧ ∀ η : ℝ, 0 < η → η ≤ E → MassBounds N μ j z₀ θ b η := by
  have cont : Continuous (fun η => Entry.allowanceLimit μ η θ) := by
    unfold Entry.allowanceLimit Entry.numberRate
    exact ((continuous_const.mul continuous_id).add
      ((continuous_const.mul (((continuous_const.mul continuous_id).add
        (continuous_const.mul Real.continuous_sqrt)).add
        ((continuous_const.mul continuous_id).div_const θ))).add
        (continuous_const.mul continuous_id))).add (continuous_const.mul continuous_id)
  have allow : ∀ᶠ η in 𝓝 (0:ℝ), Entry.allowanceLimit μ η θ < 2*(3*b)/3 :=
    (tendsto_order.mp (cont.tendsto 0)).2 _
      (by simp only [Entry.allowanceLimit,Entry.numberRate,Real.sqrt_zero,mul_zero,
        zero_add,zero_div]; positivity)
  have rem : 0 < 1/(8*(μ:ℝ))-(j:ℝ)*(3*b) := by
    linarith only [cost,show 0 ≤ 1/(8*(μ:ℝ)) by positivity]
  apply positive_interval
  filter_upwards [linear_small (4/(20*z₀)) (a := 5*b) (by positivity),
    linear_small 4 bp,linear_small 1 zero_lt_one,
    linear_small 2 (sub_pos.mpr room),
    linear_small ((μ:ℝ)*(11*(j:ℝ)*μ)) (a := 0.01) (by norm_num),
    linear_small (11*(j:ℝ)*μ) rem,allow,
    linear_small (256*(μ:ℝ)/(N*(20*z₀)^2)) (a := (3*b)/6) (by positivity),
    root_small (10^5*(μ:ℝ)/θ) bp] with η gain gap el sum light tiny paid drift root
  refine ⟨?_,gap.le,by simpa using el.le,?_,?_,?_,paid,?_,?_⟩
  · rwa [mul_div_right_comm]
  · linarith only [sum]
  · rw [mul_assoc (μ:ℝ)] at light
    exact light.le
  · linarith only [tiny]
  · unfold Transition.drift
    rw [mul_div_right_comm]
    exact drift.le
  · rw [mul_div_right_comm]
    exact root.le

end MultiTotal.Residual

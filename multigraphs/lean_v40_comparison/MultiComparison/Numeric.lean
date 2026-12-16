import MultiFactors.Stage
import MultiFactors.Frame

/-! Scale hypotheses on parameters are independent of the order
and degree. A frame uses the same numerical conventions at all
stages. -/

namespace MultiTotal.Division.Frame

open Distribution Distribution.Layer
noncomputable section

structure Parameters (μ N j : ℕ) (g b η θ z β γ : ℝ) : Prop where
  mp : 0 < μ
  np : 0 < N
  many : 4*μ ≤ j
  gp : 0 < g
  small : g ≤ 0.24
  gap : 2*g ≤ β
  bn : 0 ≤ b
  en : 0 ≤ η
  zp : 0 < z
  zn : z ≤ 0.1
  room : b+2*η < 1/(2*(μ:ℝ))
  cap : 8*θ < min 0.005 (1/(20*(μ:ℝ))/2)
  bags : 2*z < 3/(32*(μ:ℝ))
  light : (μ:ℝ)*(11*(j:ℝ)*μ*η) ≤ 0.01
  tiny : 11*(j:ℝ)*μ*η+j*b < 1/(8*(μ:ℝ))
  few : γ * μ ≤ 0.004

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    (T : Frame P C)

structure Values (N j : ℕ) (b η β : ℝ) : Prop where
  size : T.n = N*T.D
  error : T.ε = 1/Real.log T.D
  signed : T.a = j*b
  links : T.l = j*T.ε
  high : T.h = 11*(j:ℝ)*T.μ*η*T.D
  cap : T.cap = 13*(j:ℝ)*T.μ*η*T.D
  wide : T.wide = (0.001*β/T.μ)*T.D
  close : T.close = 14*(T.μ:ℝ)+14

structure Bounds (b η θ z : ℝ) : Prop where
  dp : 0 < T.D
  en : 0 ≤ T.ε
  room : 2*T.ε ≤ T.g
  loss : 2*T.ε/T.g ≤ 1/(20*(T.μ:ℝ))
  quant : 80*(T.μ:ℝ)*T.ε ≤ 1
  tiny : T.ε ≤ 0.01
  large : 1/(T.n:ℝ)+T.ε ≤ 1/(100*(T.μ:ℝ))
  budget : b+T.ε+2*η ≤ 1/(2*(T.μ:ℝ))
  rep : 8*θ+T.ε ≤ min 0.005 (1/(20*(T.μ:ℝ))/2)
  rate : (T.μ:ℝ) ≤ T.g*(Real.log T.D)^5
  trim : 2*z+tolerance T.D ≤ 3/(32*(T.μ:ℝ))
  start : (Real.log T.D)^5 ≤ T.D

variable {T} {N j : ℕ} {b η θ z β γ : ℝ}

theorem Values.scale (h : T.Values N j b η β) :
    T.ε = tolerance T.D + tolerance T.D := by
  rw [h.error]
  unfold tolerance
  rw [div_mul_eq_div_div]
  ring

theorem Values.cost (h : T.Values N j b η β)
    (s : Parameters T.μ N j T.g b η θ z β γ) :
    (T.μ:ℝ)*T.h ≤ 0.01*T.D ∧ T.wide*T.μ ≤ β*(0.001*T.D) := by
  rw [h.high,h.wide,← mul_assoc]
  refine ⟨mul_le_mul_of_nonneg_right s.light (Nat.cast_nonneg _),?_⟩
  have pos := Nat.cast_pos (α := ℝ) |>.mpr s.mp
  rw [mul_right_comm,div_mul_cancel₀ _ pos.ne']
  exact le_of_eq (by ring)

end
end MultiTotal.Division.Frame

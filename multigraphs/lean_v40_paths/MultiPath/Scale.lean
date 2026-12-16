import MultiPath.Budget
import MultiPath.Vanishing
import MultiPath.Tail

/-! Choose the stopping horizon after the density gap. Then take the
degree sufficiently large for all the resulting tests at once. -/

namespace MultiTotal.Walk

open Filter

set_option maxHeartbeats 960000 in
theorem stop_scale {γ η t n q β a T τ z H : ℝ}
    (gp : 0 < γ) (tp : 0 < t) (np : 0 < n) (qp : 0 < q) (bp : 0 < β)
    (ap : 0 < a) (cp : 0 < T) (tau : 0 < τ) (zp : 0 < z) (zl : z ≤ 1)
    (small : 1000 * η ≤ 1) (tiny : 2.5 * β ≤ 0.9 * n)
    (room : 40 * n * η < q / 4) (core : 4 * η ≤ 0.49 * z)
    (scale : 2 ≤ a * n) (base : 10 * H * a ≤ T) (cap : 10 * H * q * (100 / γ) ≤ τ)
    (tail : ∀ s : ℝ, 0 < s → ∃ (σ : ℝ) (m : ℕ),
      0 < σ ∧ σ ≤ 1 ∧ σ ≤ s ∧ σ * m ≤ H ∧ 2 * σ + (1 - σ * z) ^ (m+2) ≤ τ / 2) :
    ∃ (σ v : ℝ) (m : ℕ), ∀ᶠ d : ℕ in atTop, ∀ u : ℝ, γ*d/5 ≤ u →
      StopScale d m γ η u t ((Real.log d)^2) (2*10^8*(d:ℝ)^((1:ℝ)/3))
        (2*(Real.log d)^2) σ z n q β (a/d) (v/d) (T/d) τ (τ/4) := by
  let v := (a * (β/2))^2 / (8 * n)
  have vp : 0 < v := by unfold v; positivity
  obtain ⟨σ,m,sp,sl,cut,time,tails⟩ := tail (v * τ / (10 * (100 / γ))) (by positivity)
  have low : 10 * σ * (100 / γ) ≤ v * τ := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 10 * (100 / γ))).mp cut]
  refine ⟨σ,v,m,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    stop_vanish gp tp np bp (by positivity : 0 < τ / 4) m] with d hd err
  intro u hu
  obtain ⟨cost,vanish⟩ := err u hu
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨small,tiny,room,by positivity,by positivity,cost,sp,sl,zp.le,zl,core,
    by positivity,np,?_,div_pos vp dp,stop_level dp np ap bp,by positivity,
    stop_base dp ap time base,stop_budget gp dp vp qp time low cap,?_⟩
  · rw [show a / (d:ℝ) * (n * d) = a * n by field_simp]
    exact scale
  · linarith only [tails,vanish]

end MultiTotal.Walk

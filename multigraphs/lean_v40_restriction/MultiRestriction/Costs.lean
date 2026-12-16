import MultiProjection.Price
import MultiProjection.SinglePrice
import MultiRestriction.GroupScale
import MultiRestriction.Side

/-! Final estimates at a common threshold, independent of the
actual number of stages and of the choice of tests. -/

namespace MultiTotal.Restriction

open Filter Projection Division

structure Costs (d N μ t s : ℕ) (δ η a : ℝ) : Prop where
  prices : Prices d N μ t s δ
  single : t*((1:ℝ)/((N*d:ℕ):ℝ)) + regularCost d N μ t s 1 δ + 1 ≤ (d:ℝ)^((4:ℝ)/5)
  shore : ∀ L Z : ℕ, Z ≤ L → ∀ w : ℝ, w ≤ η →
    (L:ℝ)-Z ≤ w*d+2 → ∀ u v x y : ℝ,
      |(u-t*((L:ℝ)/((N*d:ℕ):ℝ)))-(v-t*((Z:ℝ)/((N*d:ℕ):ℝ)))| ≤
        t*w/δ+(d:ℝ)^((4:ℝ)/5) →
      0 ≤ x-u → x-u ≤ 2002*(N:ℝ)*(d:ℝ)^((7:ℝ)/8) →
      0 ≤ y-v → y-v ≤ 2002*(N:ℝ)*(d:ℝ)^((7:ℝ)/8) →
      |x-y| ≤ 2*η*d/δ+2*(d:ℝ)^((4:ℝ)/5)
  group : ∀ m : ℕ, (d:ℝ)/(2*μ) ≤ m → ∀ u v : ℝ,
    |u+v-t*(1.25*(m:ℝ)/d)| ≤ (d:ℝ)^((4:ℝ)/5) →
    u+v ≤ 1.4*m ∧ (|u-v| ≤ t*(3*a+1/Real.log d+2*η)+(d:ℝ)^((4:ℝ)/5) →
      |u-v| ≤ 5*a*d)

theorem costs (N μ : ℕ) {δ η a : ℝ} (np : 8 ≤ N) (mp : 0 < μ)
    (dp : 0 < δ) (one : δ ≤ 1) (area : 8 ≤ (N:ℝ)*δ)
    (ep : 0 < η) (ap : 0 < a) (small : 4*η ≤ a) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ t s : ℕ, t ≤ d → s ≤ 2*stageCount d+1 → Costs d N μ t s δ η a := by
  obtain ⟨A,p⟩ := prices N μ dp area
  obtain ⟨B,h⟩ := single_price N μ dp area
  obtain ⟨C,c⟩ := side_threshold N np ep dp one
  obtain ⟨E,e⟩ := group_threshold μ mp ap small
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop B,
    eventually_ge_atTop C,eventually_ge_atTop E] with d da db dc de
  intro t s td hs
  exact ⟨p d da t s td hs,h d db t s td hs,fun L Z => c d dc t L Z td,
    fun m => e d de t m td⟩

end MultiTotal.Restriction

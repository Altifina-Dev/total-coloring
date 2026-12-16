import MultiSide.Plain
import MultiTotalNext.SelectedBounds

/-!
# Degree thresholds for the exchanges and the incidence estimates

The choice of the extraction size controls the linear contribution
from the representatives. After the finitely many types are fixed,
one degree threshold absorbs the sublinear terms for every type.
-/

namespace MultiTotal.Stage

open Finset Graph
open scoped Classical

structure IncidenceCosts (d N J : ℕ) (q α : ℕ → ℝ) (γ η z : ℝ) : Prop where
  error : 2 + (d:ℝ)^((9:ℝ)/10)/γ ≤ η*d
  general : η*d + Side.limit d γ η + 3 + (d:ℝ)^((9:ℝ)/10)/γ ≤ Real.sqrt (z^2)*d
  typed : ∀ i, 3 ≤ i → i ≤ J →
    2*(((N:ℝ)+2)*α i)*d + 3 + 3*(d:ℝ)^((7:ℝ)/8) + (d:ℝ)^((9:ℝ)/10)/γ ≤ q i*d

private theorem incidence_tail {γ w : ℝ} (gp : 0 < γ) (wp : 0 < w) :
    ∃ D : ℕ, ∀ d ≥ D,
      1005 + 3*(d:ℝ)^((7:ℝ)/8) + (d:ℝ)^((9:ℝ)/10)/γ ≤ w*d := by
  let c := 1008 + 1/γ
  have cp : 0 < c := by unfold c; positivity
  obtain ⟨A,big⟩ := exists_nat_ge ((c/w)^10)
  refine ⟨max A 1,?_⟩
  intro d hd
  obtain ⟨large,one⟩ := max_le_iff.mp hd
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have base : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr one
  have step := Real.rpow_le_rpow (by positivity)
    (big.trans (Nat.cast_le.mpr large)) (by norm_num : (0:ℝ) ≤ 1/10)
  rw [← Real.rpow_natCast_mul (by positivity)] at step
  norm_num at step
  have pay := mul_le_mul_of_nonneg_right step (show 0 ≤ (d:ℝ)^((9:ℝ)/10) by positivity)
  rw [← Real.rpow_add dp,show (1:ℝ)/10+9/10 = 1 by norm_num,Real.rpow_one,
    div_mul_eq_mul_div,div_le_iff₀' wp] at pay
  have up : (d:ℝ)^((7:ℝ)/8) ≤ (d:ℝ)^((9:ℝ)/10) :=
    Real.rpow_le_rpow_of_exponent_le base (by norm_num)
  refine le_trans ?_ pay
  rw [show c = 1008 + 1/γ from rfl,add_mul,div_mul_eq_mul_div,one_mul]
  linarith only [up,Real.one_le_rpow base (by norm_num : (0:ℝ) ≤ 9/10)]

private theorem costs_at_rate (N J : ℕ) (q α : ℕ → ℝ) {γ η z : ℝ}
    (gp : 0 < γ) (zp : 0 < z) (ep : 0 < η) (low : η ≤ z/4)
    (tiny : η ≤ (z*γ/20000)^2)
    (gap : ∀ i, 3 ≤ i → i ≤ J → ((N:ℝ)+3)*α i < q i/100)
    (pos : ∀ i, 3 ≤ i → i ≤ J → 0 < α i) :
    ∃ D : ℕ, ∀ d ≥ D, IncidenceCosts d N J q α γ η z := by
  let T := insert η ((Icc 3 J).image α)
  obtain ⟨w,hw,least⟩ := exists_min_image T id ⟨η,mem_insert_self ..⟩
  have wp : 0 < w := by
    rcases mem_insert.mp hw with rfl | hw
    · exact ep
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact pos i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have we : w ≤ η := least η (mem_insert_self ..)
  have root : Real.sqrt η ≤ z*γ/20000 := Real.sqrt_le_iff.mpr ⟨by positivity,tiny⟩
  have fee : 5000*Real.sqrt η/γ ≤ z/4 := (div_le_iff₀ gp).mpr (by linarith only [root])
  have room : 2*η + 5000*Real.sqrt η/γ ≤ z := by linarith only [fee,low,zp]
  obtain ⟨D,large⟩ := incidence_tail gp wp
  refine ⟨D,?_⟩
  intro d hd
  have dn := Nat.cast_nonneg (α := ℝ) d
  have pay := large d hd
  have error : 1005 + (d:ℝ)^((9:ℝ)/10)/γ ≤ η*d := by
    have nn : 0 ≤ (d:ℝ)^((7:ℝ)/8) := by positivity
    linarith only [pay,nn,mul_le_mul_of_nonneg_right we dn]
  refine ⟨by linarith only [error],?_,?_⟩
  · have main := mul_le_mul_of_nonneg_right room dn
    rw [add_mul,div_mul_eq_mul_div] at main
    rw [Side.limit,Real.sqrt_sq zp.le]
    linarith only [main,error]
  · intro i hi hj
    have small : w ≤ α i := least _ (mem_insert_of_mem
      (mem_image_of_mem α (mem_Icc.mpr ⟨hi,hj⟩)))
    have np := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (pos i hi hj).le
    have fit : 2*(((N:ℝ)+2)*α i) + w ≤ q i := by
      linarith only [small,np,pos i hi hj,gap i hi hj]
    linarith only [pay,mul_le_mul_of_nonneg_right fit dn]

theorem incidence_costs (N : ℕ) {z γ : ℝ} (zp : 0 < z) (gp : 0 < γ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < N → ∀ (J : ℕ) (q α : ℕ → ℝ),
      (∀ i, 3 ≤ i → i ≤ J → ((N:ℝ)+3)*α i < q i/100) →
      (∀ i, 3 ≤ i → i ≤ J → 0 < α i) →
      ∃ D : ℕ, ∀ d ≥ D, IncidenceCosts d N J q α γ (3*Selection.rate N n) z := by
  let u := min (z/4) ((z*γ/20000)^2)
  have up : 0 < u := by unfold u; positivity
  obtain ⟨A,big⟩ := exists_nat_ge (3*(N:ℝ)/u)
  refine ⟨max A 1,?_⟩
  intro n hn np J q α gap pos
  obtain ⟨large,one⟩ := max_le_iff.mp hn
  have small : 3*Selection.rate N n ≤ u := by
    unfold Selection.rate
    rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ (Nat.cast_pos.mpr one)]
    exact (div_le_iff₀' up).mp (big.trans (Nat.cast_le.mpr large))
  obtain ⟨low,tiny⟩ := le_min_iff.mp small
  exact costs_at_rate N J q α gp zp (by unfold Selection.rate; positivity) low tiny gap pos

end MultiTotal.Stage

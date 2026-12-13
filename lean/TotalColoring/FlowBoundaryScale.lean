import TotalColoring.RoundGeometric

/-! All errors in the boundary estimates can be paid at a degree
threshold depending only on the jump density and the path length. -/

namespace TotalColoring.Host

open Round

structure BoundaryScale (γ : ℝ) (n d : ℕ) : Prop where
  paths : (2*(n:ℝ)+4) * (Real.log d)^2 ≤ eighth d
  initial : 3 * 85^4 * (d:ℝ)^((1:ℝ)/3) ≤ eighth d
  pair : 2 ≤ eighth d
  total : 14020 * d / γ + d * (2 * eighth d) ≤ (d:ℝ)^((19:ℝ)/10)
  room : 3 * eighth d ≤ (d:ℝ)^((19:ℝ)/20)
  slack : (d:ℝ)^((19:ℝ)/10) ≤ γ * d * ((d:ℝ)^((19:ℝ)/20) - 2)

theorem boundary_scale {γ : ℝ} (gp : 0 < γ) (n : ℕ) :
    ∃ D : ℕ, ∀ d ≥ D, BoundaryScale γ n d := by
  let C := max (max (16 * (2*(n:ℝ)+4)) (3 * 85^4)) (max (14020 / γ + 2) (1 / γ + 2))
  have cp : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3 * 85^4)
    ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨N, high⟩ := exists_nat_ge (C ^ 40)
  refine ⟨max 1 N, ?_⟩
  intro d hd
  obtain ⟨one, big⟩ := max_le_iff.mp hd
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr one
  have hp : (1:ℝ) ≤ d := Nat.one_le_cast.mpr one
  have low : C ≤ (d:ℝ)^((1:ℝ)/40) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity)
      (high.trans (Nat.cast_le.mpr big)) (by norm_num : (0:ℝ) ≤ 1/40))
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have pay {u a b : ℝ} (hu : u ≤ C) (le : 1/40 + a ≤ b) :
      u * (d:ℝ)^a ≤ (d:ℝ)^b := by
    refine (mul_le_mul_of_nonneg_right (hu.trans low) (by positivity : 0 ≤ (d:ℝ)^a)).trans ?_
    rw [← Real.rpow_add pos]
    exact Real.rpow_le_rpow_of_exponent_le hp le
  have small : 3 * 85^4 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have first : 3 ≤ C := le_trans (by norm_num) small
  have base : 1 ≤ eighth d := Real.one_le_rpow hp (by norm_num)
  refine ⟨?_, pay small (by norm_num), ?_, ?_, pay first (by norm_num), ?_⟩
  · have log : Real.log d ≤ 4*(d:ℝ)^((1:ℝ)/4) := by
      rw [Real.rpow_def_of_pos pos]
      linarith only [Real.add_one_le_exp (Real.log d * (1/4))]
    calc
      _ ≤ (2*(n:ℝ)+4) * (4*(d:ℝ)^((1:ℝ)/4))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hp) log 2) (by positivity)
      _ = 16 * (2*(n:ℝ)+4) * (d:ℝ)^((1:ℝ)/4 + 1/4) := by rw [Real.rpow_add pos]; ring
      _ ≤ _ := pay ((le_max_left _ _).trans (le_max_left _ _)) (by norm_num)
  · have bound := pay (a := 0) (b := 7/8) (le_trans (by norm_num : (2:ℝ) ≤ 3) first)
      (by norm_num)
    simpa [eighth] using bound
  · have large := pay (a := 1 + 7/8) (b := 19/10)
      (show 14020 / γ + 2 ≤ C from (le_max_left _ _).trans (le_max_right _ _)) (by norm_num)
    rw [Real.rpow_add pos, Real.rpow_one] at large
    have lower := mul_le_mul_of_nonneg_left base
      (show 0 ≤ 14020 * (d:ℝ) / γ by positivity)
    unfold eighth at *
    rw [div_eq_mul_inv] at large lower ⊢
    linarith only [large, lower]
  · have large := pay (a := 9/10) (b := 19/20)
      (show 1 / γ + 2 ≤ C from (le_max_right _ _).trans (le_max_right _ _)) (by norm_num)
    have lower : (d:ℝ)^((9:ℝ)/10) / γ ≤ (d:ℝ)^((19:ℝ)/20) - 2 := by
      rw [div_eq_mul_inv] at large ⊢
      linarith only [large, Real.one_le_rpow hp (by norm_num : (0:ℝ) ≤ 9/10)]
    rw [show (19:ℝ)/10 = 1 + 9/10 by norm_num, Real.rpow_add pos, Real.rpow_one]
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ gp).mp lower) pos.le]

end TotalColoring.Host

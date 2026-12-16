import MultiMain.TallyFinal
import TotalColoring.BalanceInterval

/-! The numerical bounds for the early recoloring. Centering the
integer score at the size of the first part accounts for unequal
part sizes in the signed difference. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {N d r : ℕ} {γ η : ℝ}

structure BalanceScale (N d : ℕ) (γ η : ℝ) : Prop where
  fit : (7*(N:ℝ)+20000/γ)+(20+30/γ)/N ≤ (d:ℝ)^((1:ℝ)/3)
  small : 20*η*d + 2*(d:ℝ)^((9:ℝ)/10) < (d:ℝ)/2

theorem balance_scale (N : ℕ) (γ : ℝ) (tiny : 20*η < 1/4) :
    ∃ D : ℕ, ∀ d ≥ D, BalanceScale N d γ η := by
  obtain ⟨M,gt⟩ := exists_nat_gt ((7*(N:ℝ)+20000/γ)+(20+30/γ)/N)
  refine ⟨max (M^3) (8^10),?_⟩
  intro d hd
  obtain ⟨hm,h8⟩ := max_le_iff.mp hd
  have high : (8 : ℝ) ^ 10 ≤ d := by exact_mod_cast h8
  have dp : (0 : ℝ) < d := lt_of_lt_of_le (by norm_num) high
  constructor
  · refine gt.le.trans ?_
    calc
      (M:ℝ) = ((M:ℝ)^3)^((1:ℝ)/3) := by
        rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (M:ℝ))]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by norm_num)
  · have base : 8 ≤ (d : ℝ) ^ ((1 : ℝ) / 10) := by
      calc
        (8 : ℝ) = (8 ^ 10 : ℝ) ^ ((1 : ℝ) / 10) := by
          rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 8)]
          norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) high (by norm_num)
    have tail : 8 * (d : ℝ) ^ ((9 : ℝ) / 10) ≤ d := by
      refine (mul_le_mul_of_nonneg_right base (Real.rpow_nonneg dp.le _)).trans_eq ?_
      rw [← Real.rpow_add dp, show (1 : ℝ) / 10 + 9 / 10 = 1 by norm_num, Real.rpow_one]
    linarith only [mul_lt_mul_of_pos_right tiny dp,tail]

theorem within_mean (a : Fin r → ℕ) (h : ∀ i j, a i ≤ a j + 2)
    (L : ℕ) (s : (∑ i, a i) ≤ L) (i : Fin r) :
    (a i : ℝ) ≤ 2 + (L:ℝ) / r := by
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from Nat.zero_lt_of_lt i.isLt)
  have le := sum_le_sum (s := univ) (fun j _ => h i j)
  rw [sum_add_distrib, sum_const, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul] at le
  have b : (r:ℝ) * a i ≤ L + (r:ℝ)*2 := by
    exact_mod_cast le.trans (Nat.add_le_add_right s _)
  rw [← sub_le_iff_le_add',le_div_iff₀ rp]
  linarith only [b]

theorem signed_range (a b : Fin r → ℕ) (s t : ℕ) (cap : ∀ i, b i ≤ t)
    (range : ∀ i j, (a i : ℤ) - b i ≤ (a j : ℤ) - b j + 2)
    (small : |∑ i, ((a i : ℝ) - b i - ((s:ℝ) - t))| < r) :
    (∀ i, |(a i : ℝ) - b i - ((s:ℝ) - t)| ≤ 2) ∧
    (∑ i, |(a i : ℝ) - b i - ((s:ℝ) - t)|) ≤ r := by
  let v (i) := a i + (t - b i)
  have eq (i) : (v i : ℝ) - s = (a i : ℝ) - b i - ((s:ℝ) - t) := by
    unfold v
    rw [Nat.cast_add,Nat.cast_sub (cap i)]
    ring
  have le (i j) : v i ≤ v j + 2 := by
    unfold v
    have := range i j
    have := cap i
    have := cap j
    omega
  have m := TotalColoring.Kempe.interval v s le
  simp only [eq, Fintype.card_fin] at m
  exact m small

end
end MultiTotal.Stage

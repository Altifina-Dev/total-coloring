import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A common incidence bound for the weighted light-contact and
endpoint-protection tests. Both use a dyadic count allowance well
below their final weighted budget. -/

namespace TotalColoring.Flow

private theorem quadratic (n : ℕ) (large : 4 ≤ n) : (n:ℝ)^2 ≤ 2^n := by
  induction n,large using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have lower : (4:ℝ) ≤ n := by exact_mod_cast hn
      rw [pow_succ (2:ℝ) n]
      push_cast
      nlinarith only [ih,lower,sq_nonneg ((n:ℝ)-4)]

theorem charge_scale {δ x : ℝ} (pos : 0 < δ) (base : 40 ≤ δ*x) (large : 12800 ≤ δ^2*x) :
    ∃ n : ℕ, (1/2:ℝ)^n * x ≤ 1/128 ∧ 2*n + (6:ℝ) ≤ δ*x/2 := by
  let n := ⌈δ*x/10⌉₊
  have above : δ*x/10 ≤ (n:ℝ) := Nat.le_ceil _
  have low : 4 ≤ n := by exact_mod_cast (show (4:ℝ) ≤ n by linarith only [base,above])
  have xp : 0 < x := pos_of_mul_pos_right (by linarith only [base] : 0 < δ*x) pos.le
  have below : (n:ℝ) < δ*x/10 + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨n,?_,by linarith only [below,base]⟩
  rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity)]
  have size := pow_le_pow_left₀ (by positivity) above 2
  linarith only [size, quadratic n low, mul_le_mul_of_nonneg_right large xp.le]

theorem guard_scale {τ u : ℝ} (pos : 0 < τ) (small : 200*u ≤ τ) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ m : ℕ, (1/2:ℝ)^m * d ≤ 1/128 ∧
      32 * (3 * (d:ℝ) / 5 * u) + 2 * m + 6 ≤ (d:ℝ) / 5 * τ := by
  let δ := τ/5
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨A,hA⟩ := exists_nat_ge (40/δ)
  obtain ⟨B,hB⟩ := exists_nat_ge (12800/δ^2)
  refine ⟨max A B, ?_⟩
  intro d hd
  obtain ⟨da,db⟩ := max_le_iff.mp hd
  have base := (div_le_iff₀ hp).mp (hA.trans (Nat.cast_le.mpr da))
  have large := (div_le_iff₀ (pow_pos hp _)).mp (hB.trans (Nat.cast_le.mpr db))
  obtain ⟨m,inc,room⟩ := charge_scale hp (x := d) (by rwa [mul_comm]) (by rwa [mul_comm])
  refine ⟨m,inc,?_⟩
  unfold δ at room
  linarith only [room,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg d),
    mul_nonneg pos.le (Nat.cast_nonneg d)]

theorem light_scale {θ ν a u : ℝ} (pos : 0 < θ) (base : 40 * θ ≤ ν)
    (tiny : 12800 * θ ≤ ν^2) (small : 64 * (a*u) ≤ ν) :
    ∃ k : ℕ, (1/2:ℝ)^k * (1/θ) ≤ 1/128 ∧
      32 * (a * u / θ) + 2 * k + 6 ≤ ν / θ := by
  have vp := lt_of_lt_of_le (by positivity : 0 < 40*θ) base
  obtain ⟨k,inc,room⟩ := charge_scale vp (x := 1/θ)
    (by rw [mul_one_div]; exact (le_div_iff₀ pos).mpr base)
    (by rw [mul_one_div]; exact (le_div_iff₀ pos).mpr tiny)
  refine ⟨k,inc,?_⟩
  rw [mul_one_div] at room
  have cmp := div_le_div_of_nonneg_right small pos.le
  rw [mul_div_assoc] at cmp
  linarith only [room,cmp]

end TotalColoring.Flow

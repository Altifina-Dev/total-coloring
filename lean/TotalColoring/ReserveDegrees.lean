import TotalColoring.ReserveGap

/-! The two factors have complementary relative degrees in the
trimmed graph. The original degree differs from the trimmed one
by at most twice the denominator of the jump fraction. -/

namespace TotalColoring.Reserve

noncomputable section

def share (j : ℕ) := 1 / (2 : ℝ)^j

theorem share_small {j : ℕ} (hj : 2 ≤ j) : 0 < share j ∧ share j ≤ 1/4 := by
  refine ⟨by unfold share; positivity, one_div_le_one_div_of_le (by norm_num) ?_⟩
  exact (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans (pow_le_pow_right₀ (by norm_num) hj)

structure Degrees (d j k h : ℕ) : Prop where
  ke : Even k
  he : Even h
  kh : k ≤ h
  hd : h ≤ d
  low : share j * d - 3 ≤ k
  high : (k : ℝ) ≤ share j * d
  restLow : (1 - share j) * d - 2 * ((2^j:ℕ):ℝ) ≤ h
  restHigh : (h : ℝ) ≤ (1 - share j) * d

theorem degrees {d t j k : ℕ} (hj : 2 ≤ j) (ke : Even k) (td : t ≤ d)
    (dt : d ≤ t + 1) (lo : 2^j * k ≤ t) (hi : t < 2^j * (k+2)) :
    Degrees d j k (2^j*k-k) := by
  obtain ⟨pos, small⟩ := share_small hj
  have two : 2 ≤ 2 ^ j := by
    exact (by decide : 2 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_right (by decide) hj)
  have kt : k + k ≤ 2 ^ j * k := by simpa [two_mul] using Nat.mul_le_mul_right k two
  have low : 2 ^ j * k ≤ d := lo.trans td
  have upper : d ≤ 2 ^ j * k + 2 * 2 ^ j := by
    rw [mul_add, mul_comm _ 2] at hi
    omega
  have adj : share j * ((2^j*k : ℕ) : ℝ) = k := by
    unfold share
    push_cast
    field_simp
  have high' : (k : ℝ) ≤ share j * d := adj.ge.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr low) pos.le)
  have both : (d : ℝ) ≤ ((2^j*k:ℕ):ℝ) + 2 * ((2^j:ℕ):ℝ) := by exact_mod_cast upper
  have inv : share j * ((2^j:ℕ):ℝ) = 1 := by unfold share; push_cast; field_simp
  have rem : ((2^j*k-k:ℕ):ℝ) = ((2^j*k:ℕ):ℝ) - k := Nat.cast_sub (by omega)
  refine ⟨ke, ?_, by omega, by omega, ?_, high', ?_, ?_⟩
  · obtain ⟨m, hm⟩ := ke.mul_left (2 ^ j)
    obtain ⟨n, hn⟩ := ke
    exact ⟨m - n, by omega⟩
  · linarith only [mul_le_mul_of_nonneg_left both pos.le, inv, adj]
  · linarith only [both, high', rem]
  · have nn : 0 ≤ 1 - share j := by linarith
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr low) nn, adj, rem]

end
end TotalColoring.Reserve

import MultiSplit.Theorem

/-! Trim the current degree to an even multiple of the number of
factors. Keeping one less multiple of twice that number leaves
enough degree on both sides for Lemma 14.2. -/

namespace MultiTotal.Division

def stageDegree (d q : ℕ) := 2*(d/(2*q)-1)

theorem stage_bounds {D d q t : ℕ} {z : ℝ} (dt : D ≤ 2*q*t) (qt : q*t ≤ D)
    (dp : d ≤ D) (low : 10*z*D ≤ (d:ℝ)) (high : 1 ≤ z*(t:ℝ))
    (zp : 0 < z) (qp : 0 < q) (large : 0 < D) :
    let k := stageDegree d q
    0 < k ∧ Even k ∧ 6*z*t ≤ (k:ℝ) ∧ k ≤ 2*t ∧
      q*k+2*q ≤ d ∧ d < q*k+4*q ∧ d ≤ 2*(q*k) := by
  let k := stageDegree d q
  let n := d/(2*q)
  have tp : 0 < t := by
    by_contra! no
    rw [show t = 0 by omega,mul_zero] at dt
    omega
  have qr : 0 < (q:ℝ) := Nat.cast_pos.mpr qp
  have base : 10*z*((q:ℝ)*t) ≤ d :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast qt : (q:ℝ)*t ≤ D) (by positivity)).trans low
  have scaled := mul_le_mul_of_nonneg_left high qr.le
  have room : 10*q ≤ d := by
    exact_mod_cast (show 10*(q:ℝ) ≤ d by linarith only [base,scaled])
  have one : 1 ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mpr (by omega)
  have eq : q*k+2*q = 2*q*n := by
    change q*(2*(n-1))+2*q = 2*q*n
    calc
      _ = 2*q*(n-1+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel one]
  have sum : d%(2*q) + 2*q*n = d := Nat.mod_add_div d (2*q)
  have rem := Nat.mod_lt d (by omega : 0 < 2*q)
  have trim : q*k+2*q ≤ d := by omega
  have less : d < q*k+4*q := by omega
  have top : d ≤ 2*(q*k) := by omega
  have lower : 6*z*t ≤ (k:ℝ) := by
    have le : (d:ℝ) < (q:ℝ)*k+4*q := by exact_mod_cast less
    apply (mul_le_mul_iff_right₀ qr).mp
    linarith only [base,scaled,le]
  have kp : 0 < k := Nat.cast_pos.mp ((by positivity : 0 < 6*z*t).trans_le lower)
  have upper : k ≤ 2*t := by
    apply Nat.le_of_mul_le_mul_left _ qp
    rw [← mul_assoc,mul_comm q 2]
    omega
  exact ⟨kp,even_two_mul _,lower,upper,trim,less,top⟩

theorem stage_permitted {p d q k : ℕ} {z : ℝ} (qp : 0 < q) (even : Even k)
    (bk : b₀ p z ≤ k) (bq : b₀ p z ≤ q) (trim : q*k+2*q ≤ d) :
    Permitted p z d (q*k) :=
  .inr (.inr ⟨even.mul_left q,bk.trans (Nat.le_mul_of_pos_left _ qp),by omega⟩)

end MultiTotal.Division

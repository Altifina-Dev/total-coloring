import MultiFactors.NumbersScale

/-! The published representative counts, v40 lines 7061–7085. The 12000μ
estimate controls either shore separately. For their sum use 20000μ. -/

namespace MultiTotal.Division

noncomputable section

def printedMin (μ D l r : ℕ) (b θ : ℝ) : ℕ :=
  ⌈10000*(μ:ℝ)*(1 + |(l:ℝ)-r| + Real.sqrt (2*b) + b/(θ*D))⌉₊

theorem printed_numbers (μ D l r : ℕ) (b θ : ℝ) (mp : 1 ≤ μ) (dp : 0 < D)
    (tp : 0 < θ) (bn : 0 ≤ b) (diff : (D:ℝ)*|(l:ℝ)-r| ≤ b) :
    ∃ R S : ℕ, R+r = S+l ∧ (R+S)%2 = (l+r)%2 ∧ 10000*μ ≤ min R S ∧
      0.999 * ((max R S : ℕ):ℝ) ≤ ((min R S : ℕ):ℝ) ∧
      Real.sqrt (2*b) + b/(6*(θ*D)) < ((min R S : ℕ):ℝ) ∧
      ((max R S:ℕ):ℝ) ≤ numberBound μ D b θ ∧
      ((R+S:ℕ):ℝ) ≤ numberLimit μ D b θ ∧ min R S = printedMin μ D l r b θ := by
  let k := printedMin μ D l r b θ
  let R := k + (l-r)
  let S := k + (r-l)
  have low : min R S = k := by unfold R S; omega
  have high : max R S = k + (l-r) + (r-l) := by unfold R S; omega
  have offset : ((l-r:ℕ):ℝ) + ((r-l:ℕ):ℝ) = |(l:ℝ)-r| := by
    rcases le_total l r with h | h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_add,Nat.cast_sub h,
        abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,add_zero,Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  have one : (1:ℝ) ≤ μ := by exact_mod_cast mp
  have gap := (le_div_iff₀' (by positivity : 0 < (D:ℝ))).mpr diff
  have a := abs_nonneg ((l:ℝ)-r)
  have u := Real.sqrt_nonneg (2*b)
  have v : 0 ≤ b/(θ*D) := by positivity
  have up : b/(6*(θ*D)) ≤ b/(θ*D) :=
    div_le_div_of_nonneg_left bn (by positivity)
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  let t := 10000*(μ:ℝ)*(1 + |(l:ℝ)-r| + Real.sqrt (2*b) + b/(θ*D))
  have floor : t ≤ (k:ℝ) := Nat.le_ceil t
  have ceil : (k:ℝ) < t + 1 := Nat.ceil_lt_add_one (by positivity)
  have lower := le_mul_of_one_le_left (show 0 ≤ |(l:ℝ)-r| + Real.sqrt (2*b) + b/(θ*D)
    by positivity) one
  have upper := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α := ℝ) μ)
  unfold t at floor ceil
  refine ⟨R,S,by unfold R S; omega,by unfold R S; omega,?_,?_,?_,?_,?_,low⟩
  · rw [low]
    have h : 10000*(μ:ℝ) ≤ k := by linarith only [floor,a,u,v,lower]
    exact_mod_cast h
  · rw [low,high,Nat.cast_add,Nat.cast_add]
    linarith only [offset,floor,a,u,v,one,lower]
  · rw [low]
    linarith only [floor,one,a,u,v,up,lower]
  · rw [high,Nat.cast_add,Nat.cast_add]
    unfold numberBound
    linarith only [offset,ceil,gap,one,upper,lower,a,u,v]
  · unfold R S numberLimit
    push_cast
    linarith only [offset,ceil,gap,one,upper]

/-- At the type scale the square root term costs at most 2(N+2)√α D.
The small value of θ absorbs the constant and the other terms. -/
theorem printed_type (μ D N : ℕ) (b θ α : ℝ) (mp : 1 ≤ μ) (dp : 0 < D)
    (tp : 0 < θ) (tl : θ ≤ 1/4) (ap : 0 < α) (al : α ≤ 1)
    (cap : b ≤ 2*((N:ℝ)+2)*α*D^2) (large : 1 ≤ Real.sqrt α * D) :
    numberLimit μ D b θ ≤ 10^5*(μ:ℝ)*(N+2)*Real.sqrt α/θ*D := by
  let L := (N:ℝ)+2
  let h := L*Real.sqrt α
  have one : 1 ≤ L := by unfold L; linarith only [Nat.cast_nonneg (α := ℝ) N]
  have lp : 0 < L := zero_lt_one.trans_le one
  have hp : 0 < h := by unfold h; positivity
  have le : α ≤ Real.sqrt α := Real.le_sqrt_of_sq_le (by nlinarith only [ap,al])
  have step (x : ℝ) (e : L*α ≤ x) : b ≤ 2*x*D^2 := by
    rw [mul_assoc (2:ℝ) _ α] at cap
    exact cap.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left e (by norm_num)) (sq_nonneg _))
  have root : b ≤ 2*h^2*D^2 := by
    apply step
    unfold h
    rw [mul_pow,Real.sq_sqrt ap.le]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [one]) ap.le
  have pay : b/D ≤ 2*(h*D) := by
    rw [div_le_iff₀ (by positivity : 0 < (D:ℝ))]
    exact (step h (mul_le_mul_of_nonneg_left le lp.le)).trans_eq (by ring)
  have sqrt : Real.sqrt (2*b) ≤ 2*(h*D) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [root]⟩
  have debt : b/(θ*D) ≤ 2*(h*D/θ) := by
    rw [mul_comm θ,← div_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right pay tp.le
  have room : 1 ≤ h*D :=
    large.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) one) (Nat.cast_nonneg _))
  have four : 4*(h*D) ≤ h*D/θ := by
    rw [le_div_iff₀ tp]
    linarith only [mul_le_mul_of_nonneg_left tl (show 0 ≤ h*D by positivity)]
  have terms : 2 + b/D + Real.sqrt (2*b) + b/(θ*D) ≤ 3.5*(h*D/θ) := by
    linarith only [room,four,pay,sqrt,debt]
  have paid := mul_le_mul_of_nonneg_left terms (Nat.cast_nonneg (α := ℝ) μ)
  have cover := le_mul_of_one_le_left (show 0 ≤ h*D/θ by positivity)
    (show (1:ℝ) ≤ μ by exact_mod_cast mp)
  refine le_trans (b := 10^5*(μ:ℝ)*(h*D/θ)) ?_ (by unfold h L; exact le_of_eq (by ring))
  unfold numberLimit
  linarith only [paid,cover,room,four,pay]

end
end MultiTotal.Division

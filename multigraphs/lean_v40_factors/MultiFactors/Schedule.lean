import MultiFactors.Stage

/-! The even reserve and the number of stages in Proposition 14.3.
Stage a is the last stage. If r is positive it takes between one and
the full width of matchings. For r zero it takes none. -/

namespace MultiTotal.Division

theorem reserve_degree (D : ℕ) {γ : ℝ} (gp : 0 < γ) :
    ∃ d₀ : ℕ, Even d₀ ∧ |(d₀:ℝ) - γ*D/4| ≤ 1 := by
  let t := (γ*D/4 + 1)/2
  have nn : 0 ≤ t := by unfold t; positivity
  have lo := Nat.floor_le nn
  have hi := Nat.lt_floor_add_one t
  refine ⟨2 * ⌊t⌋₊,even_two_mul _,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,abs_le]
  unfold t at *
  constructor <;> linarith only [lo,hi]

variable {c j D δ d₀ n r p : ℕ} {γ L : ℝ}

private theorem first_degree (start : δ = D ∨ δ = D-1) :
    (D:ℝ) ≤ δ + 1 ∧ δ ≤ D := by
  exact ⟨by exact_mod_cast (show D ≤ δ + 1 by omega),by omega⟩

theorem reserve_room (gl : γ ≤ 1) (large : 20 ≤ γ*D) (start : δ = D ∨ δ = D-1)
    (near : |(d₀:ℝ)-γ*D/4| ≤ 1) :
    d₀ ≤ δ ∧ γ*D/5 ≤ (d₀:ℝ) ∧ γ*D/5 ≤ ((δ-d₀:ℕ):ℝ) := by
  have low := (first_degree start).1
  have up := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) D) gl
  obtain ⟨a,b⟩ := abs_le.mp near
  have sub : d₀ ≤ δ := Nat.cast_le.mp (show (d₀:ℝ) ≤ δ by linarith only [large,low,up,b])
  refine ⟨sub,by linarith only [large,a],?_⟩
  rw [Nat.cast_sub sub]
  linarith only [large,low,up,b]

private theorem last_stage {q t : ℕ} (qp : 0 < q) (cap : r ≤ t*q) :
    ∃ a : ℕ, a*q ≤ r ∧ r ≤ (a+1)*q ∧ (r = 0 ∨ a*q < r) ∧ a+1 ≤ t+1 := by
  let a := (r-1)/q
  have eq : (r-1)%q + a*q = r-1 := by
    rw [mul_comm a]
    exact Nat.mod_add_div _ _
  have lt := Nat.mod_lt (r-1) qp
  have upper : a ≤ t := Nat.le_of_mul_le_mul_right (by omega : a*q ≤ t*q) qp
  exact ⟨a,by omega,by rw [add_mul,one_mul]; omega,by omega,by omega⟩

theorem Width.schedule (h : Width c j D n (γ/20) L) (large : 20 ≤ γ*D)
    (start : δ = D ∨ δ = D-1) (even : Even δ) (res : Even d₀)
    (near : |(d₀:ℝ)-γ*D/4| ≤ 1) (sum : r+p = D) (pal : γ*D ≤ (p:ℝ)) :
    ∃ a : ℕ, a*2^n ≤ r ∧ r ≤ (a+1)*2^n ∧ (r = 0 ∨ a*2^n < r) ∧
      a+1 ≤ 2*stageCount D+1 ∧
      ∀ i ≤ a, let d := δ-d₀-i*2^n
               Even d ∧ γ*D/2 ≤ (d:ℝ) ∧ d ≤ D ∧ d+d₀+i*2^n = δ ∧
                 ((r-i*2^n:ℕ):ℝ)+γ*D/2 ≤ (d:ℝ) := by
  have cap : r ≤ 2*stageCount D * 2^n := by
    rw [mul_right_comm]
    exact (show r ≤ D by omega).trans h.upper.le
  obtain ⟨a,used,full,last,steps⟩ := last_stage (by positivity) cap
  refine ⟨a,used,full,last,steps,?_⟩
  have width_even : Even (2^n : ℕ) := by
    have ne := h.np
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [pow_succ,mul_comm]
    exact even_two_mul _
  obtain ⟨lo,hi⟩ := first_degree start
  have total : (r:ℝ)+p = D := by exact_mod_cast sum
  have room : (r:ℝ) + d₀ + γ*D/2 ≤ δ := by
    linarith only [total,lo,pal,(abs_le.mp near).2,large]
  have sub : r+d₀ ≤ δ := by
    exact_mod_cast (show (r:ℝ)+d₀ ≤ δ by linarith only [large,room])
  intro i ia
  let d := δ-d₀-i*2^n
  have before : i*2^n ≤ r := (Nat.mul_le_mul_right _ ia).trans used
  have eq : d+d₀+i*2^n = δ := by unfold d; omega
  have real : (d:ℝ)+d₀+((i*2^n:ℕ):ℝ) = δ := by
    rw [← Nat.cast_add,← Nat.cast_add,eq]
  have pay : ((r-i*2^n:ℕ):ℝ)+γ*D/2 ≤ (d:ℝ) := by
    rw [Nat.cast_sub before]
    linarith only [real,room]
  refine ⟨?_,?_,by change d ≤ D; omega,eq,pay⟩
  · have step := width_even.mul_left i
    rw [Nat.even_iff] at even res step
    change Even d
    rw [Nat.even_iff]
    omega
  · exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans pay

end MultiTotal.Division

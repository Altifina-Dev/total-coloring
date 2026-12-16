import MultiType.Parameters

/-! Shrink each extraction coefficient for the representative bound
and for the two costs of assigning colors to larger parts. -/

namespace MultiTotal.FixedColor

private theorem smaller {N : ℕ} {a b q z ρ : ℝ} (h : Typed.Small N a q z ρ)
    (bp : 0 < b) (le : b ≤ a) : Typed.Small N b q z ρ :=
  ⟨bp,lt_of_le_of_lt (mul_le_mul_of_nonneg_left le (by positivity)) h.col,h.fee,
    (mul_le_mul_of_nonneg_left le (by norm_num)).trans h.save,
    (mul_le_mul_of_nonneg_left le (by positivity)).trans h.floor,
    (mul_le_mul_of_nonneg_left le (by positivity)).trans h.pair,
    (mul_le_mul_of_nonneg_left le (by positivity)).trans h.degree,
    (mul_le_mul_of_nonneg_left le (by positivity)).trans h.row⟩

private theorem allowance {u v : ℝ} (un : 0 ≤ u) (vp : 0 < v) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, 0 < x → x ≤ b → u*x ≤ v := by
  refine ⟨v/(u+1),by positivity,?_⟩
  intro x xp hx
  have pay := (le_div_iff₀' (by positivity : 0 < u+1)).mp hx
  linarith only [pay,xp]

theorem coefficients (N μ : ℕ) {θ w ρ t : ℝ} (hp : 0 < θ) (wp : 0 < w)
    (rp : 0 < ρ) (tp : 0 < t) (tl : t ≤ 1) (q : ℕ → ℝ)
    (qp : ∀ i, 3 ≤ i → 0 < q i) (qs : ∀ i, 3 ≤ i → q i ≤ t/10) :
    ∃ α : ℕ → ℝ, ∀ i, 3 ≤ i →
      Typed.Small N (α i) (q i) (w^2) ρ ∧ 0 < α i ∧ α i ≤ 1 ∧
      10^12*(μ:ℝ)^2*(N+2)^2*α i ≤ θ^2*(q i)^2 ∧
      10^6*((N:ℝ)+5)^2*(Typed.cap N:ℝ)*α i ≤ ρ*t ∧
      10000*((N:ℝ)+5)*α i ≤ ρ*t := by
  obtain ⟨A,ok⟩ := Typed.coefficients N (sq_pos_of_pos wp) rp q qp
    (fun i hi => by linarith only [qs i hi,tl])
  obtain ⟨x,xp,hx⟩ := allowance
    (show 0 ≤ 10^6*((N:ℝ)+5)^2*(Typed.cap N:ℝ) by positivity) (mul_pos rp tp)
  obtain ⟨y,yp,hy⟩ := allowance (show 0 ≤ 10000*((N:ℝ)+5) by positivity) (mul_pos rp tp)
  have pay (i : ℕ) (hi : 3 ≤ i) := allowance
    (show 0 ≤ 10^12*(μ:ℝ)^2*(N+2)^2 by positivity)
    (mul_pos (sq_pos_of_pos hp) (sq_pos_of_pos (qp i hi)))
  choose! z zp hz using pay
  let α (i : ℕ) := min (A i) (min (z i) (min x y))
  refine ⟨α,?_⟩
  intro i hi
  have a := ok i hi
  have pos : 0 < α i := lt_min a.positive (lt_min (zp i hi) (lt_min xp yp))
  have sub : α i ≤ A i ∧ α i ≤ z i ∧ α i ≤ x ∧ α i ≤ y := by
    rw [← le_min_iff,← le_min_iff,← le_min_iff]
  obtain ⟨ha,hz',hx',hy'⟩ := sub
  exact ⟨smaller a pos ha,pos,ha.trans (a.tiny.trans (by norm_num)),
    hz i hi _ pos hz',hx _ pos hx',hy _ pos hy'⟩

end MultiTotal.FixedColor

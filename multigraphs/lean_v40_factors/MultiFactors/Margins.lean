import MultiSplit.Theorem

/-! Estimates relative to the graph at the beginning of a stage.
Keep errors in counts until the last division. -/

namespace MultiTotal.Division.Plan

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E J : Type} [DecidableEq E] {G : Graph V E} {p : ℕ}
    (P : Plan G J p)

structure Margins (A : Finset E) (d : ℕ) (z : ℝ) : Prop where
  regular : ∀ x, x ∈ P.X ∨ x ∈ P.W → (G.star A x).card = d
  rep : ∀ x, x ∉ P.X → x ∉ P.W → ((G.star A x).card:ℝ) ≤ (1-z)*d
  bags : ∀ x ∈ P.W, 2*z*d ≤ ((P.bag A x).card:ℝ)

variable [Fintype V]

structure Close (A U : Finset E) (k m N : ℕ) (z : ℝ) : Prop where
  sub : U ⊆ A
  regular : ∀ x, x ∈ P.X ∨ x ∈ P.W → (G.star U x).card = m
  classes : ∀ x, x ∈ P.X ∨ x ∈ P.W → ∀ j,
    |(P.cl U x j:ℝ) - ((m:ℝ)/k) * P.cl A x j| ≤ 2 * a₁ p z
  bags : ∀ x ∈ P.W, |((P.bag U x).card:ℝ) - ((m:ℝ)/k) * (P.bag A x).card| ≤ 2 * a₁ p z
  degree : ∀ x, |((G.star U x).card:ℝ) - ((m:ℝ)/k) * (G.star A x).card| ≤ 2 * a₁ p z
  signs : ∀ i, |P.signed U i - ((m:ℝ)/k) * P.signed A i| ≤ 2 * a₁ p z
  cells : ∀ t, |(P.count U t:ℝ) - ((m:ℝ)/k) * P.count A t| ≤ 2 * a₁ p z
  induced : ∀ S ⊆ P.X, S.card ≤ N →
    |mass U (inSet G S) - ((m:ℝ)/k) * mass A (inSet G S)| ≤ 32 * err m * S.card

variable {P} {A U : Finset E} {k m N : ℕ} {z : ℝ}

omit [Fintype V] in
theorem Margins.ready (h : P.Margins A k z) (zp : 0 < z) : P.Ready A k z := by
  refine ⟨h.regular,?_,?_⟩
  · intro x
    by_cases reg : x ∈ P.X ∨ x ∈ P.W
    · exact (h.regular x reg).le
    obtain ⟨l,r⟩ := not_or.mp reg
    exact Nat.cast_le (α := ℝ) |>.mp ((h.rep x l r).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [zp])))
  · intro x hx
    exact le_trans (by linarith only [mul_nonneg zp.le (Nat.cast_nonneg (α := ℝ) k)])
      (h.bags x hx)

theorem Close.ready (h : P.Close A U k m N z) (old : P.Margins A k z) (kp : 0 < k)
    (room : 2 * a₁ p z ≤ z*m) : P.Ready U m z := by
  have pos : (0:ℝ) < k := Nat.cast_pos.mpr kp
  have cancel (t : ℝ) : (m:ℝ)/k * (t*k) = t*m := by field_simp
  have nn : (0:ℝ) ≤ (m:ℝ)/k := by positivity
  refine ⟨h.regular,?_,?_⟩
  · intro x
    by_cases reg : x ∈ P.X ∨ x ∈ P.W
    · exact (h.regular x reg).le
    obtain ⟨l,r⟩ := not_or.mp reg
    have le := mul_le_mul_of_nonneg_left (old.rep x l r) nn
    rw [cancel] at le
    exact Nat.cast_le (α := ℝ) |>.mp (by linarith only [le,room,(abs_le.mp (h.degree x)).2])
  · intro x hx
    have le := mul_le_mul_of_nonneg_left (old.bags x hx) nn
    rw [cancel] at le
    linarith only [le,room,(abs_le.mp (h.bags x hx)).1]

theorem first (h : P.Good A U k m N z) (zp : 0 < z)
    (trim : 3 * err k ≤ 32 * err m) : P.Close A U k m N z := by
  have cost : a₁ p z ≤ 2 * a₁ p z := by
    have nn : 0 ≤ a₁ p z := by unfold a₁ a₀; positivity
    linarith only [nn]
  exact ⟨h.sub,h.regular,fun x hx i => (h.classes x hx i).trans cost,
    fun x hx => (h.bags x hx).trans cost,fun x => (h.degree x).trans cost,
    fun i => (h.signs i).trans cost,fun t => (h.cells t).trans cost,
    fun S sub size => (h.induced S sub size).trans
      (mul_le_mul_of_nonneg_right trim (Nat.cast_nonneg _))⟩

end
end MultiTotal.Division.Plan

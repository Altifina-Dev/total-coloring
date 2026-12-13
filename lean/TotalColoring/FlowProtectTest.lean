import TotalColoring.FlowProtect
import TotalColoring.FlowLong

/-! Normalize the endpoint tests to the unit interval. Multiple
transfers with the same endpoint can only increase the sum of the
test values, so this implication needs no distinctness assumption. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)

def protectTest (x : V) (c : C) (y : V) : ℝ :=
  if y ∈ S then (d:ℝ) / 5 * D.protectCoef h x c y else 0

theorem protectTest_nn (x : V) (c : C) (y : V) : 0 ≤ D.protectTest h x c y := by
  unfold protectTest
  split
  · exact mul_nonneg (by positivity) (D.protectCoef_nn h x c y)
  · exact le_rfl

theorem protectTest_range (ht : 0 ≤ τ) (half : d ≤ 2 * Fintype.card C)
    (x : V) (c : C) (y : V) : 0 ≤ D.protectTest h x c y ∧ D.protectTest h x c y ≤ 1 := by
  refine ⟨D.protectTest_nn h x c y, ?_⟩
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 5) h.big)
  unfold protectTest
  split
  next hy =>
    exact (mul_le_mul_of_nonneg_left (D.protectCoef_cap h ht half x c y hy)
      (by positivity : 0 ≤ (d:ℝ)/5)).trans_eq (by field_simp)
  · exact zero_le_one

variable {starts : C → Finset V} {n₀ : ℕ}

theorem protect_end_range (ht : 0 ≤ τ) (half : d ≤ 2 * Fintype.card C)
    (x : V) (i : Flow.Index starts) (a : Flow.Pick V n₀) :
    0 ≤ Flow.endpoint (D.protectTest h x) i a ∧ Flow.endpoint (D.protectTest h x) i a ≤ 1 := by
  unfold Flow.endpoint
  split
  · exact D.protectTest_range h ht half x i.1 a.1
  · exact ⟨le_rfl, zero_le_one⟩

theorem protect_end_incidence (half : d ≤ 2 * Fintype.card C)
    (i : Flow.Index starts) (a : Flow.Pick V n₀) :
    ∑ x ∈ S, Flow.endpoint (D.protectTest h x) i a ≤ d := by
  by_cases long : a.2.isSome
  · by_cases real : a.1 ∈ S
    · simp only [Flow.endpoint, ite_eq_left long, protectTest, ite_eq_left real, ← mul_sum]
      exact (mul_le_mul_of_nonneg_left (D.protect_incidence h half i.1 a.1 real)
        (by positivity : 0 ≤ (d:ℝ)/5)).trans_eq (by ring)
    · simp [Flow.endpoint, long, protectTest, real]
  · simp [Flow.endpoint, long]

theorem protect_end_mean (rd : Fintype.card C ≤ d) (x : V) (hx : x ∈ S)
    (W : Flow.Table starts n₀) {τ₂ : ℝ} (tp : 0 ≤ τ₂) (cap : W.EndCap (τ₂ / d)) :
    Flow.mean W.law (Flow.endpoint (D.protectTest h x)) ≤ 3 * (d:ℝ) / 5 * τ₂ := by
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 5) h.big)
  have total : ∑ c, ∑ y, D.protectTest h x c y ≤ (d:ℝ) / 5 * (3 * d) := by
    simp only [protectTest, sum_ite_mem, univ_inter, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (D.protect_total h rd x hx) (by positivity)
  refine (W.mean_endpoint cap _ (D.protectTest_nn h x)).trans ?_
  refine (mul_le_mul_of_nonneg_right total (by positivity : 0 ≤ τ₂ / d)).trans_eq ?_
  field_simp

theorem protectTest_apply (x : V) (chosen : Flow.Index starts → Flow.Pick V n₀)
    (U : C → Finset V) (incl : ∀ c, U c ⊆ S)
    (cover : ∀ c, ∀ y ∈ U c, ∃ i, i.1 = c ∧ (chosen i).1 = y ∧ (chosen i).2.isSome)
    {t : ℝ} (test : ∑ i, Flow.endpoint (D.protectTest h x) i (chosen i) ≤ (d:ℝ) / 5 * t) :
    ∑ c, ∑ y ∈ U c, D.protectCoef h x c y ≤ t := by
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 5) h.big)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ) / 5)
  let hits (c : C) := univ.filter fun i : Flow.Index starts => i.1 = c ∧ (chosen i).2.isSome
  refine le_trans ?_ test
  calc
    _ = ∑ c, ∑ y ∈ U c, D.protectTest h x c y := by
      simp only [mul_sum]
      exact sum_congr rfl fun c _ => sum_congr rfl fun y hy => by
        rw [protectTest, ite_eq_left (incl c hy)]
    _ ≤ ∑ c, ∑ i ∈ hits c, D.protectTest h x c (chosen i).1 := by
      apply sum_le_sum
      intro c _
      have sub (y) (hy : y ∈ U c) : ∃ i ∈ hits c, y ∈ ({(chosen i).1} : Finset V) := by
        obtain ⟨i, col, rfl, long⟩ := cover c y hy
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, col, long⟩, mem_singleton_self _⟩
      simpa only [sum_singleton] using protect_cover (U c) (hits c) (fun i => {(chosen i).1})
        (D.protectTest h x c) (D.protectTest_nn h x c) sub
    _ = _ := by
      simp only [hits, sum_filter, ite_and]
      rw [sum_comm]
      simp [Flow.endpoint]

theorem protect_end_test (rd : Fintype.card C ≤ d) (x : V) (hx : x ∈ S)
    (W : Flow.Table starts n₀) {τ₂ : ℝ} (tp : 0 ≤ τ₂) (cap : W.EndCap (τ₂ / d))
    (chosen : Flow.Index starts → Flow.Pick V n₀) (U : C → Finset V) (incl : ∀ c, U c ⊆ S)
    (cover : ∀ c, ∀ y ∈ U c, ∃ i, i.1 = c ∧ (chosen i).1 = y ∧ (chosen i).2.isSome)
    {m : ℕ} (budget : ∑ i, Flow.endpoint (D.protectTest h x) i (chosen i) ≤
      32 * Flow.mean W.law (Flow.endpoint (D.protectTest h x)) + 2 * m + 6)
    (arithmetic : 32 * (3 * (d:ℝ) / 5 * τ₂) + 2 * m + 6 ≤ (d:ℝ) / 5 * τ) :
    ∑ c, ∑ y ∈ U c, D.protectCoef h x c y ≤ τ := by
  refine D.protectTest_apply h x chosen U incl cover (budget.trans ?_)
  linarith only [D.protect_end_mean h rd x hx W tp cap, arithmetic]

end
end TotalColoring.Oriented.System

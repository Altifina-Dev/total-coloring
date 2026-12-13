import TotalColoring.SlotsMatching

/-!
# Relating the vertex cap to the budget for unused slots

Using ⌈K⌉ available pairs per color is enough for the Hall argument.
The vertex cap and this many pairs fit into the error term for the
prescribed palettes.
-/

namespace TotalColoring

open SimpleGraph Finset Overfull Conformability
open CoreAllowances LargeCore

theorem LargeCore.budget_for_slots {K α : ℝ} (big : 100 ≤ K) {j : ℕ} (pos : 0 < j)
    (thin : 4 * α ≤ savings K j) :
    K ≤ 2 * (⌈K⌉₊ : ℝ) ∧ α * (1 + 2 * ⌈K⌉₊ : ℕ) ≤ 1 / 100 ∧
    (⌈4 * K / savings K j⌉₊ : ℝ) + (1 + 2 * ⌈K⌉₊ : ℕ) ≤ 130 * (j : ℝ)^3 * K^3 := by
  have ep := savings_pos big pos
  have k : 0 < K := by linarith
  have one : (1 : ℝ) ≤ (j : ℝ)^3 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ j from pos))
  have three : ((1 + 2 * ⌈K⌉₊ : ℕ) : ℝ) ≤ 3 * K := by
    push_cast
    linarith only [Nat.ceil_lt_add_one k.le, big]
  refine ⟨by linarith only [Nat.le_ceil K, big], ?_, ?_⟩
  · have step : savings K j * (3 * K) ≤ 4 / 100 := by
      unfold savings
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have sq : 100 * K ≤ K^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right one (sq_nonneg K), sq, k]
    linarith only [step, mul_le_mul thin three (by positivity) ep.le]
  · have expr : 4 * K / savings K j = 120 * (j : ℝ)^3 * K^3 := by
      rw [savings, div_div_eq_mul_div]
      ring
    have cap := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * K / savings K j)
    have power : K ≤ K^3 := le_self_pow₀ (by linarith) (by decide)
    linarith only [cap, expr, three, big, power, mul_le_mul_of_nonneg_right one (by positivity :
      0 ≤ K^3)]

/-- A core with the stated walk, degree and boundary bounds is ready for
the ordinary slot theorem once the previous local vertex cap holds. -/
theorem AssignedCore.large_input_of_cap {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {P : PartialTotalColoring G (Fin (d + 2))} (C : AssignedCore P)
    {a : CoreAllowances} {L : ℝ} {J : ℕ}
    (big : 100 ≤ L + 2) (shape : C.shape = .ordinary) (t : LargeCoreType)
    (typeBound : t.j ≤ J) (large : threshold (L + 2) t.j ≤ d)
    {α : ℝ} (small : α ≤ a.η t.j) (thin : a.η t.j ≤ 1 / 100)
    (sparse : 4 * α ≤ savings (L + 2) t.j)
    (size : d ≤ t.j * (C.n - d)) (order : (C.n : ℝ) ≤ (L + 2) * d)
    (degree : let _ := C.adj
              ∀ x, (1 - α) * d ≤ (C.H.degree x : ℝ))
    (walks : let _ := C.adj
             ∀ x y, (C.n : ℝ) ^ (t.length - 1) / t.j ≤
               ((C.H.finsetWalkLength t.length x y).card : ℝ))
    (boundary : ∀ c, (C.boundaryCount univ c : ℝ) ≤ a.η t.j * d)
    (vertices : ∀ c, C.vertices univ c ≤ ⌈4 * (L + 2) / savings (L + 2) t.j⌉₊) :
    C.LargeOrdinaryInput a L J := by
  have pos : 0 < t.j := lt_of_lt_of_le (by decide : 0 < 3) (t.long.trans t.short)
  obtain ⟨pairs, row, cap⟩ := budget_for_slots big pos sparse
  have lower : d + 2 ≤ C.n := by
    by_contra! h
    have low := (max_le_iff.mp large).1
    have smallSize := Nat.mul_le_mul_left t.j (show C.n - d ≤ 1 by omega)
    have growth : t.j ≤ t.j ^ 3 := Nat.le_self_pow (by decide) _
    omega
  exact .ordinary shape t typeBound α small thin lower order degree walks _ _
    pairs row cap boundary vertices

end TotalColoring

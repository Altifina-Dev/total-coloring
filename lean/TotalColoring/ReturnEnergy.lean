import TotalColoring.ReturnEnergyTriple
import TotalColoring.SpreadBounds

/-! Section 7. Sum the balancing inequalities only over missed vertices.
The first two tests give squared norms. The diagonal of the third
test ensures that its row counts every miss with the same assignment. -/

namespace TotalColoring.StoppedWalk.Kernel

open Finset Matrix
open scoped Classical

theorem normSq_power_set {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (h : Kernel A) (X : Finset V) (n : ℕ) :
    normSq ((A ^ n) *ᵥ fun y => if y ∈ X then 1 else 0) =
      ∑ x ∈ X, ∑ y ∈ X, (A ^ (2*n)) x y := by
  let f (y : V) : ℝ := if y ∈ X then 1 else 0
  calc
    _ = dotProduct f ((A ^ (2*n)) *ᵥ f) := by
      rw [two_mul, pow_add, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        (h.power n).sym]
      simp only [f, dotProduct, normSq, sq]
    _ = _ := by
      simp only [f, mulVec, dotProduct, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
        zero_mul, sum_ite_mem, univ_inter]

variable {V C : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    {S : Finset V} {E : V → Option (Finset V)} {d q : ℕ} {γ L : ℝ}
    {G : SimpleGraph V} {B : Oriented.System.Classes G C} {sets : Finset (Finset V)}
    (h : Kernel A)

include h

theorem triple_row (gp : 0 < γ) (lp : 0 < L)
    (spread : Spread.Bounds B S (triple A S E d γ L q) sets d) (c : C)
    (X : Finset V) (sub : X ⊆ S.filter (B.free c)) (i : Fin 3) (x : V) (hx : x ∈ X) :
    ∑ y ∈ X, triple A S E d γ L q i x y ≤ 6 * 85^4 := by
  obtain ⟨hit, free⟩ := mem_filter.mp (sub hx)
  have nn := h.triple_nn S E d γ L q gp.le lp.le
  calc
    _ ≤ ∑ y ∈ S.filter (B.free c), triple A S E d γ L q i x y :=
      sum_le_sum_of_subset_of_nonneg sub fun y _ _ => nn i x y
    _ ≤ ∑ j, ∑ y ∈ S.filter (B.free c), triple A S E d γ L q j x y :=
      single_le_sum (f := fun j => ∑ y ∈ S.filter (B.free c), triple A S E d γ L q j x y)
        (fun j _ => sum_nonneg fun y _ => nn j x y) (mem_univ i)
    _ ≤ _ := spread.rows c x hit free

theorem triple_exceptional (gp : 0 < γ) (lp : 0 < L)
    (spread : Spread.Bounds B S (triple A S E d γ L q) sets d) (c : C) (T : Finset V) :
    ((S.filter fun x => B.free c x ∧ E x = some T).card : ℝ) ≤ 6 * 85^4 := by
  let X := S.filter fun x => B.free c x ∧ E x = some T
  have sub : X ⊆ S.filter (B.free c) := by
    intro x hx
    obtain ⟨live, free, _⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨live, free⟩
  change (X.card : ℝ) ≤ _
  rcases X.eq_empty_or_nonempty with empty | ⟨x, hx⟩
  · rw [empty, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨live, _, assigned⟩ := mem_filter.mp hx
  refine le_trans ?_ (h.triple_row gp lp spread c X sub 2 x hx)
  apply le_of_eq
  calc
    _ = ∑ _y ∈ X, (1 : ℝ) := by simp
    _ = _ := by
      apply sum_congr rfl
      intro y hy
      obtain ⟨live', _, assigned'⟩ := mem_filter.mp hy
      simp [live, live', assigned, assigned']

theorem triple_energy (dp : 0 < d) (gp : 0 < γ) (lp : 0 < L)
    (spread : Spread.Bounds B S (triple A S E d γ L q) sets d) (c : C)
    (X : Finset V) (sub : X ⊆ S.filter (B.free c)) (plain : ∀ x ∈ X, E x = none) :
    normSq (A *ᵥ fun y => if y ∈ X then 1 else 0) ≤
      5 * (6 * 85^4) * X.card / (γ * d) ∧
    normSq ((A ^ q) *ᵥ fun y => if y ∈ X then 1 else 0) ≤
      (6 * 85^4) * X.card / (L * d) := by
  have bound (i : Fin 3) (n : ℕ) (a : ℝ)
      (eq : ∀ x ∈ X, ∀ y ∈ X, triple A S E d γ L q i x y = a * (A ^ (2*n)) x y) :
      a * normSq ((A ^ n) *ᵥ fun y => if y ∈ X then 1 else 0) ≤ (6 * 85^4) * X.card := by
    rw [h.normSq_power_set, mul_sum]
    calc
      _ ≤ ∑ _x ∈ X, (6:ℝ) * 85^4 := by
        apply sum_le_sum
        intro x hx
        rw [mul_sum]
        refine le_trans ?_ (h.triple_row gp lp spread c X sub i x hx)
        exact sum_le_sum fun y hy => (eq x hx y hy).symm.le
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have first := bound 0 1 (γ * d / 5) (by
    intro x hx y hy
    rw [triple_zero, ite_eq_left ⟨(mem_filter.mp (sub hx)).1, (mem_filter.mp (sub hy)).1⟩,
      mul_one])
  have second := bound 1 q (L * d) (by
    intro x hx y hy
    rw [triple_one, ite_eq_left ⟨(mem_filter.mp (sub hx)).1, (mem_filter.mp (sub hy)).1,
      plain x hx, plain y hy⟩])
  rw [pow_one] at first
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith only [first]
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact second

end TotalColoring.StoppedWalk.Kernel

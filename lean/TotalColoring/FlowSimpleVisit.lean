import TotalColoring.FlowSimpleVisitCost

/-! Section 7. A first jump from a missed vertex uses an actual
edge. The small number of missed neighbors bounds the mass at any
first landing. Marking both ends of all matching steps then counts
exactly the visits after the start. -/

namespace TotalColoring.StoppedWalk.JumpData

open Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V] {M R K : Matrix V V ℝ} {S : Finset V}
    {σ t δ b p : ℝ} {good : V → Prop} (h : JumpData S M R K good σ t δ b p)
    (T : Finset V) (miss : ∀ x ∈ T, ¬good x)

include h miss

theorem pair_first (z : V) : ∑ x ∈ T, (R + K) x z ≤ b * p := by
  obtain ⟨U, size, away⟩ := h.few z
  have off (x) (hx : x ∈ T) (outside : x ∉ T ∩ U) : (R + K) x z = 0 := by
    have flip : R x z = R z x := congrArg (fun A : Matrix V V ℝ => A z x) h.real_sym
    have hu : x ∉ U := fun hit => outside (mem_inter.mpr ⟨hx, hit⟩)
    rw [Matrix.add_apply, flip, h.no_short x (h.missed x (miss x hx)) z,
      away x (miss x hx) hu, zero_add]
  rw [← sum_subset inter_subset_left off]
  calc
    _ ≤ ∑ _x ∈ T ∩ U, p := by
      apply sum_le_sum
      intro x hx
      rw [Matrix.add_apply, h.no_short x (h.missed x (miss x (mem_inter.mp hx).1)) z, add_zero]
      exact h.cap x z
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans size) h.cap_nn

variable [DecidableEq V] {n : ℕ}

theorem pair_visit (μ : V → V → PairRoute V n → ℝ)
    (dom : ∀ x y r, μ x y r ≤ 2 * pairWeight (R + K) M n x y r) (v : V) :
    (∑ x ∈ T, ∑ y, ∑ r : PairRoute V n,
      if v ∈ vertices r.1.val r.2.1 y r.2.2 then μ x y r else 0) ≤
      4 * (n : ℝ) * (b * p) := by
  let m := fun x y => v = x ∨ v = y
  have eq : mask M m = base M {v} := by
    ext x y
    simp [mask, m, base, avoid, eq_comm]
  have cost : (∑ x, removed M (mask M m) x) +
      (∑ z, removed (R + K) (mask (R + K) (fun _ _ => False)) z) ≤ 2 := by
    rw [eq, mask_empty]
    have bound := risk_total h.matching {v}
    rw [card_singleton, Nat.cast_one, mul_one] at bound
    have zero : ∑ z, removed (R + K) (R + K) z = 0 := by simp [removed]
    rw [zero, add_zero]
    exact bound
  have main := pair_marked h.matching h.original T (mul_nonneg h.count_nn h.cap_nn)
    (h.pair_first T miss) μ dom m (fun _ _ => False) (by norm_num) cost
  simp only [m, hits_vertex] at main
  exact main.trans_eq (by ring)

end TotalColoring.StoppedWalk.JumpData

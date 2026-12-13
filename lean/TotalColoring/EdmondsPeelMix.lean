import TotalColoring.EdmondsData
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Recover perfect matching marginals by adding one matching to a mixture. -/

namespace TotalColoring.Edmonds.Peeling

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {l r : E → V} {w : E → ℝ} {M : Finset E}

private theorem point_eq (M : Finset E) (a : ℝ) (e : E) :
    (∑ N : Finset E, if e ∈ N then (if N = M then a else 0) else 0) =
      if e ∈ M then a else 0 := by
  rw [sum_eq_single M]
  · simp
  · intro N _ ne
    simp [ne]
  · simp

theorem atom (hm : Perfect l r w M) (eq : ∀ e, w e = if e ∈ M then 1 else 0) :
    Decomposes l r w := by
  refine ⟨fun N => if N = M then 1 else 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro N
    by_cases ne : N = M <;> simp [ne]
  · simp
  · exact fun e => (point_eq M 1 e).trans (eq e).symm
  · intro N hN
    by_cases ne : N = M
    · exact ne.symm ▸ hm
    · simp [ne] at hN

theorem mix (hm : Perfect l r w M) {a : ℝ} (ha : 0 ≤ a) (lt : a < 1) {u : E → ℝ}
    (eq : ∀ e, (if e ∈ M then a else 0) + (1 - a) * u e = w e) :
    Decomposes l r u → Decomposes l r w := by
  rintro ⟨p, m, good⟩
  let f (N : Finset E) := (if N = M then a else 0) + (1 - a) * p N
  have pos : 0 < 1 - a := sub_pos.mpr lt
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro N
    unfold f
    exact add_nonneg (by split <;> first | exact ha | exact le_rfl) (mul_nonneg pos.le (m.1 N))
  · unfold f
    rw [sum_add_distrib, ← mul_sum, m.2.1]
    simp
  · intro e
    have split_sum (N : Finset E) :
        (if e ∈ N then f N else 0) =
        (if e ∈ N then if N = M then a else 0 else 0) +
          (1 - a) * (if e ∈ N then p N else 0) := by
      by_cases he : e ∈ N <;> simp [he, f]
    simp_rw [split_sum]
    rw [sum_add_distrib, point_eq, ← mul_sum, m.2.2, eq]
  · intro N hN
    by_cases ne : N = M
    · exact ne.symm ▸ hm
    have hp : 0 < p N := pos_of_mul_pos_right (by simpa [f, ne] using hN) pos.le
    have perf := good N hp
    refine ⟨?_, perf.2⟩
    intro e he
    rw [← eq e]
    exact add_pos_of_nonneg_of_pos (by split <;> first | exact ha | exact le_rfl)
      (mul_pos pos (perf.1 e he))

end
end TotalColoring.Edmonds.Peeling

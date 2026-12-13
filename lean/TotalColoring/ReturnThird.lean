import TotalColoring.ReturnExceptional
import TotalColoring.ReturnEnergyTriple

/-! Section 7. A nonzero row of the third balancing matrix is the
indicator of the vertices assigned to one paired core. The additional
tests from the early stages therefore bound its entire request sum. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset Round StoppedWalk
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η ε₀ s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    [DecidableEq (P.Vertex G L d)] {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (h : P.WalkInput G R Q N j γ η)
    (a : P.Classes G R Q (P.assignments G Q ε₀) J γ s)

include h a

theorem assigned_requests (ep : 0 < ε₀) (S : Finset (P.Vertex G L d)) :
    ∑ y ∈ P.assigned G Q ε₀ S, (requests J y : ℝ) ≤
      8 * η * d / ε₀ + Restore.allowance d := by
  by_cases hit : (P.assigned G Q ε₀ S).Nonempty
  · obtain ⟨x, hx⟩ := hit
    have mem := (P.exception_some G Q ε₀ ((P.mem_assigned G Q ε₀ x S).mp hx)).2.1
    refine (a.small _ (P.assigned_mem G Q ε₀ mem)).trans ?_
    have le := mul_le_mul_of_nonneg_left (h.assigned_card ep S) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_div_assoc] at le
    refine add_le_add (le.trans_eq ?_) le_rfl
    ring
  · rw [not_nonempty_iff_eq_empty.mp hit, sum_empty]
    have pos := h.eta_pos
    unfold Restore.allowance
    positivity

theorem third_row (small : 16 * η ≤ ε₀) (reserve : Restore.allowance d ≤ (d : ℝ) / 2)
    (L₀ : ℝ) (q : ℕ) (x : P.Vertex G L d) :
    ∑ y ∈ P.liveZone G L d, triple (P.transition G Q) (P.liveZone G L d)
      (P.exception G Q ε₀) d γ L₀ q 2 x y * requests J y ≤ d := by
  cases hx : P.exception G Q ε₀ x with
  | none => simp [hx]
  | some S =>
    have live := (P.exception_some G Q ε₀ hx).1
    have ep : 0 < ε₀ := by linarith only [h.eta_pos, small]
    have cap : 8 * η * d / ε₀ ≤ (d : ℝ) / 2 := by
      rw [div_le_iff₀ ep]
      linarith only [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) d)]
    have budget := (h.assigned_requests a ep S).trans (add_le_add cap reserve)
    rw [add_halves] at budget
    let W := triple (P.transition G Q) (P.liveZone G L d) (P.exception G Q ε₀) d γ L₀ q 2
    have off (y) (_ : y ∈ P.liveZone G L d) (hy : y ∉ P.assigned G Q ε₀ S) :
        W x y * requests J y = 0 := by
      unfold W
      rw [triple_two, ite_eq_right, zero_mul]
      exact fun hit => hy ((P.mem_assigned G Q ε₀ y S).mpr (hit.2.2.1.symm.trans hx))
    refine (sum_subset (P.assigned_live G Q ε₀ S) off).symm.le.trans ?_
    refine le_trans (le_of_eq (sum_congr rfl ?_)) budget
    intro y hy
    have eq := (P.mem_assigned G Q ε₀ y S).mp hy
    have inside := P.assigned_live G Q ε₀ S hy
    simp [W, live, inside, hx, eq]

end TotalColoring.Host.Parts.WalkInput

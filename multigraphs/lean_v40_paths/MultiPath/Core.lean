import MultiStep.Exceptional
import TotalColoring.Endpoints

/-! Removing protected names can only reduce the mass of the
actual reserve steps from a paired core. -/

namespace MultiTotal.Walk.ReserveData

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {R F : Finset E} {D : V → ℝ} {A B : I → Finset V} {S : Finset V}
    {d N γ η u t l : ℝ} {M K : Matrix V V ℝ} {good : V → Prop}
    {σ z δ b c T : ℝ} {n : ℕ} (p : ReserveData G R D A B S d N γ η u t l)

include p

theorem core_weight (i : I) :
    (∑ y ∈ A i ∪ B i, ∑ x, actual G (R \ F) u y x) ≤ 4 * η * d := by
  rw [Finset.sum_comm (f := fun y x => actual G (R \ F) u y x)]
  refine le_trans ?_ (p.total_mass i)
  apply sum_le_sum
  intro x _
  unfold coreMass
  apply sum_le_sum
  intro y _
  exact (actual_mono G p.scale.up.le sdiff_subset y x).trans_eq
    (congrArg (fun L : Matrix V V ℝ => L x y) (actual_sym G R u))

theorem core_bound (data : JumpData S M (actual G (R \ F) u) K good σ z δ b c)
    (small : 4 * η ≤ 0.49 * z) (i : I) :
    (∑ x ∈ S, ∑ y ∈ A i ∪ B i, accepted S M (actual G (R \ F) u) K σ z n T x y) ≤
      3 * z * width (A i) (B i) := by
  refine data.accepted_core _ ?_ ?_ (p.core_weight i) ?_
  · exact disjoint_left.mpr fun x hx hs => p.zones.out x hs i hx
  · rw [card_union_of_disjoint (p.zones.ab i), Nat.cast_add, two_mul, width]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  · linarith only [mul_le_mul_of_nonneg_right small p.scale.dp.le,
      mul_le_mul_of_nonneg_left (p.pairs i).size data.factor_nn]

end
end MultiTotal.Walk.ReserveData

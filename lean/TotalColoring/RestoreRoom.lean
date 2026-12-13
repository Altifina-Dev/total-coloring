import TotalColoring.RestoreStagePrune

/-! The singleton tests leave enough original neighbors for
the helper edges. The tests on the two sides control the total
number of helpers needed. -/

namespace TotalColoring.Restore

open Finset Split Round SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {G W : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel W.Adj]
    {q : V → ℕ} {t d p N : ℕ} {u b : ℝ} {R : Finset (V × V)}
    {A : Finset (Finset V)} {B : Finset (Finset (V × V))}
    (cut : Pruned G W A B q t d u b R)

include cut

theorem Pruned.single (fam : Family A d p N) (small : u ≤ err d) (x : V) :
    (deficit R x : ℝ) ≤ 2 * err d := by
  have est := cut.2.2.1 _ (fam.singles x)
  rw [card_singleton, sum_singleton, Nat.cast_one] at est
  linarith only [est, small]

theorem Pruned.side (fam : Family A d p N) (un : 0 ≤ u)
    (lim : 1001 * (N : ℝ) * u + err d ≤ d) {S : Finset V} (hs : S ∈ A) :
    (∑ x ∈ S, deficit R x) ≤ d := by
  have size : (S.card : ℝ) ≤ 1001 * N := by exact_mod_cast fam.size S hs
  exact Nat.cast_le (α := ℝ) |>.mp ((cut.2.2.1 S hs).trans
    ((add_le_add (mul_le_mul_of_nonneg_right size un) le_rfl).trans lim))

theorem Pruned.neighbors (fam : Family A d p N) (small : u ≤ err d)
    (D : SimpleGraph V) [DecidableRel D.Adj] (S : Finset V) (x : V)
    (side : D.neighborFinset x ⊆ S)
    (room : (excess G D x : ℝ) + 2 * err d + b ≤ t) :
    b ≤ (((remaining G R).neighborFinset x ∩ S).card : ℝ) := by
  let P := remaining G R
  have sub : P ≤ G := fun _ _ adj => adj.1
  have gap := excess_mono G P D sub x
  have eq := card_sdiff_add_card_inter (P.neighborFinset x) (D.neighborFinset x)
  rw [card_neighborFinset_eq_degree] at eq
  have cnt : excess P D x + (P.neighborFinset x ∩ D.neighborFinset x).card +
      deficit R x = t := by
    change (_ \ _ : Finset V).card + _ + _ = _
    rw [eq]
    exact cut.2.1 x
  have cnt' := congrArg (Nat.cast (R := ℝ)) cnt
  simp only [Nat.cast_add] at cnt'
  have le := card_le_card (inter_subset_inter (Subset.refl (P.neighborFinset x)) side)
  apply le_trans _ (Nat.cast_le.mpr le)
  linarith only [room, Nat.cast_le (α := ℝ) |>.mpr gap, cnt', cut.single fam small x]

end
end TotalColoring.Restore

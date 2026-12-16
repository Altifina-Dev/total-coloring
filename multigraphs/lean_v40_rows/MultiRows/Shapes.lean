import MultiGrouped.ExtractBounds

/-! The parts used in mixed cores all come from the later selection.
For an untested core the initial degree still applies because the
opposite side is also untested. This gives one pointwise bound
independent of the walk type. -/

namespace MultiTotal.Rows

open Finset Graph Graph.Selection
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d n N m μ : ℕ} {α : ℕ → ℝ} {β γ r a η ξ : ℝ} (X : G.Extraction d n N m α r a β γ)
    (L : X.later.Tests) {c : Cutoffs N n} (parts : X.later.FixedPartBounds c L a (fixedScale μ))

local notation "hostP" => X.later.hostParts L X.bound X.positive X.first
local notation "Z" => X.later.absorb L

theorem part_nonempty (i : ↥X.A ⊕ X.later.idx) : ((hostP).part i).Nonempty := by
  cases i with
  | inl s => exact (X.first.core s.val s.property).nonempty
  | inr i =>
    exact (card_pos.mp ((X.later.data i.val.1).positive i.val.2)).mono ((Z).old_sub G d i)

include parts

private theorem later_inside (ha : a ≤ ξ) (ht : 2*c.θ ≤ ξ)
    (i : X.later.idx) (x : V) (hx : x ∈ (Z).enlarged G d i) :
    (1-ξ)*d ≤ ((G.star ((Z).retained G d i) x).card:ℝ) := by
  by_cases test : (Z).tested i
  · obtain ⟨_,_,_,_,_,_,tight,small,_⟩ := parts i
    by_cases large : (Z).tight i
    · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left ha _) (Nat.cast_nonneg d)).trans
        ((tight test large).2.1 x hx)
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left ht _) (Nat.cast_nonneg d)).trans
      ((small test large).2.2 x hx)
  refine (Z).minimum_degree X.bound X.positive (i := i) ?_ ?_ x hx
  · exact fun y hy => (mul_le_mul_of_nonneg_right (sub_le_sub_left (c.loss.trans ht) _)
      (Nat.cast_nonneg d)).trans (X.later.initial_degree i y hy)
  intro other
  change L.test (X.later.pair i).val.1 at other
  rw [X.later.pair_core] at other
  exact (test other).elim

theorem part_point (ha : a ≤ ξ) (ht : 2*c.θ ≤ ξ) (i : ↥X.A ⊕ X.later.idx)
    (x : V) (hx : x ∈ (hostP).part i) :
    ((G.star (G.keptEdges hostP) x).card:ℝ) ≤ ξ*d := by
  have low : (1-ξ)*d ≤ ((G.star (G.retainedPart hostP i) x).card:ℝ) := by
    cases i with
    | inl s =>
      rw [(Z).hostParts_first X.bound X.positive X.first (X.later.host_away L)]
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left ha _) (Nat.cast_nonneg d)).trans
        ((X.first_bounds s.property).2.2 x hx)
    | inr i =>
      rw [(Z).hostParts_later X.bound X.positive X.first (X.later.host_away L)]
      exact later_inside X L parts ha ht i x hx
  have cap : ((G.star (G.keptEdges hostP) x).card:ℝ) +
      (G.star (G.retainedPart hostP i) x).card ≤ d := by
    rw [← Nat.cast_add,G.kept_degree hostP hx]
    exact Nat.cast_le.mpr ((G.deg_le x).trans X.bound)
  linarith only [low,cap]

theorem shape (scale : 3*rate N n ≤ η) (ha : a ≤ ξ) (ht : 2*c.θ ≤ ξ)
    (i : ↥X.A ⊕ X.later.idx) (hi : i ∉ (X.grouping L).K ∨ (hostP).opposite i ≠ i) :
    8*(1/(10*(μ:ℝ)))*d ≤ (((hostP).part i).card:ℝ) ∧
    (((hostP).part i).card:ℝ) ≤ ((N:ℝ)+2)*d ∧
    Grouping.weight (P := hostP) G ((hostP).part i) ≤ η*d^2 ∧
    |(((hostP).part i).card:ℝ) - ((hostP).part ((hostP).opposite i)).card| ≤ η*d ∧
    ∀ x ∈ (hostP).part i, ((G.star (G.keptEdges hostP) x).card:ℝ) ≤ ξ*d := by
  cases i with
  | inl s => exact (hi.elim (fun h => h (X.group_first L s)) (fun h => h rfl)).elim
  | inr i =>
    obtain ⟨low,high,_,_,_,gap,_⟩ := parts i
    exact ⟨low,high,X.later_weight L scale i,
      gap.trans (mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg d)),
      part_point X L parts ha ht (.inr i)⟩

end
end MultiTotal.Rows

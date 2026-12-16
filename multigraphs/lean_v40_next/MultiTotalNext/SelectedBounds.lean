import MultiTotalNext.Selected

/-! Estimates for all the later parts in Theorem 5.1. The bound on
the change of side size uses the original cut budget on that side. -/

namespace MultiTotal.Graph.Selection

open Finset TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Graph V E}
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ : ℝ} {Y : Finset V}
    (P : G.Selection D n N J α β γ Y) (T : P.Tests)

def rate (N n : ℕ) := (N:ℝ)*(1/(n:ℝ))

include T in
theorem size_diff [Fintype V] (bound : G.delta ≤ D) (dp : 0 < D) (i : P.idx) :
    ((P.part (P.pair i)).card:ℝ) ≤ (P.part i).card + rate N n * D := by
  have b := P.budget T (P.pair i)
  change ∑ x ∈ P.part (P.pair i), ((D:ℝ) - G.edgeTo (P.part (P.pair (P.pair i))) x) ≤
    rate N n * D^2 at b
  rw [P.invol, sum_sub_distrib, sum_const, nsmul_eq_mul, G.sum_edgeTo_comm] at b
  have u : ∑ x ∈ P.part i, G.edgeTo (P.part (P.pair i)) x ≤ (P.part i).card * (D:ℝ) := by
    calc
      _ ≤ ∑ _x ∈ P.part i, (D:ℝ) := sum_le_sum fun x _ =>
        (G.edgeTo_le_deg _ x).trans (by exact_mod_cast (G.deg_le x).trans bound)
      _ = _ := by simp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < D by positivity)
  nlinarith only [b,u]

include T in
theorem m_bound [Fintype V] (bound : G.delta ≤ D) (dp : 0 < D) (i : P.idx) :
    ((P.data i.val.1).m:ℝ) ≤ (P.part i).card + rate N n * D := by
  have opp := P.size_diff T bound dp i
  rw [P.pair_part] at opp
  have same : ((P.part i).card:ℝ) ≤ (P.part i).card + rate N n * D :=
    le_add_of_nonneg_right (by unfold rate; positivity)
  change (((P.data i.val.1).side i.val.2).card:ℝ) ≤ _ at same
  rw [Piece.m, Nat.cast_max, max_le_iff]
  cases h : i.val.2
  · rw [h] at same opp
    exact ⟨same,opp⟩
  · rw [h] at same opp
    exact ⟨opp,same⟩

variable [Fintype V] [DecidableRel G.underlying.Adj]

theorem expanded_size (bound : G.delta ≤ D) (dp : 0 < D) (small : rate N n ≤ 1) (i : P.idx) :
    (((P.absorb T).enlarged G D i).card : ℝ) ≤ ((N:ℝ)+2)*D := by
  have base : ((P.part i).card : ℝ) ≤ (N:ℝ)*D := by
    exact_mod_cast (P.data i.val.1).size_bound i.val.2
  apply ((P.absorb T).enlarged_size bound dp (P.budget T) i).trans
  change ((P.part i).card : ℝ) + 2 * rate N n * D ≤ _
  linarith only [base,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg D (α := ℝ))]

theorem expanded_degree (bound : G.delta ≤ D) (dp : 0 < D) {a : ℝ}
    (initial : 1/(n:ℝ) ≤ a) (scale : ∀ s, T.test s → 2*T.threshold s ≤ a)
    (i : P.idx) (x : V) (hx : x ∈ (P.absorb T).enlarged G D i) :
    (1-a)*D ≤ G.edgeTo ((P.absorb T).enlarged G D ((P.absorb T).paired i)) x := by
  rw [(P.absorb T).retained_degree bound dp hx]
  apply (P.absorb T).minimum_degree bound dp _ (scale _) _ hx
  intro v hv
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left initial 1) (Nat.cast_nonneg D)).trans
    (P.initial_degree i v hv)

theorem expanded_budget (bound : G.delta ≤ D) (dp : 0 < D) (i : P.idx) :
    ∑ x ∈ (P.absorb T).enlarged G D i,
      ((D:ℝ) - (G.star ((P.absorb T).retained G D i) x).card) ≤
        3*rate N n*D^2 :=
  (P.absorb T).boundary_budget bound dp (P.budget T) i

omit [Fintype V] in
theorem unchanged (i : P.idx) (skip : ¬ T.test i.val.1) :
    (P.absorb T).enlarged G D i = P.part i := by
  apply Subset.antisymm _ ((P.absorb T).old_sub G D i)
  intro x hx
  rcases mem_union.mp hx with old | new
  · exact old
  · have hit : T.test (P.pair i).val.1 := (mem_filter.mp new).2.1
    rw [P.pair_core] at hit
    exact (skip hit).elim

omit [Fintype V] in
theorem untested_degree (i : P.idx) (skip : ¬ T.test i.val.1)
    (x : V) (hx : x ∈ (P.absorb T).enlarged G D i) :
    (1-α (P.data i.val.1).j)*D ≤ G.edgeTo ((P.absorb T).enlarged G D (P.pair i)) x := by
  rw [P.unchanged T i skip] at hx
  rw [P.unchanged T (P.pair i) (by rwa [P.pair_core]),P.pair_part]
  apply le_trans _ ((P.data i.val.1).degree i.val.2 x hx)
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_right _ _) _) (Nat.cast_nonneg _)

end
end MultiTotal.Graph.Selection

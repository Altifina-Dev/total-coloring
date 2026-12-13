import TotalColoring.FlowAvoidCost

/-! At a visited vertex charge one for the entire color class.
On the other rows charge the two transition costs. -/

namespace TotalColoring.Oriented.System

open Finset Selection
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)

theorem avoid_rows (H : Transfers V C) {a b : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b)
    (first : ∀ c x, x ∉ H.used c → ∑ y ∈ H.used c, D.M c x y ≤ b)
    (jump : ∀ c x, x ∉ H.used c → ∑ y ∈ H.used c, (D.R c + D.K c) x y ≤ 2*a*D.p)
    (degree : ∀ x, ((univ.filter (H.insertedAt x)).card : ℝ) ≤ 2*a)
    (x : V) (hx : x ∈ S) (sites : ((univ.filter fun c => x ∈ H.used c).card : ℝ) ≤ a) :
    ∑ p ∈ ((D.menu h).graph.incident (.inl x)).filter H.badRoute,
      full S D.weights p ≤ a +
        (Fintype.card C : ℝ) * (((n:ℝ)+2)*b + ((n:ℝ)+1)*(4*a*D.p)) := by
  let M := D.menu h
  let rows (c : C) := (M.graph.row (.inl x) c).filter H.badRoute
  let cost := ((n:ℝ)+2)*b + ((n:ℝ)+1)*(4*a*D.p)
  have sub (p) (hp : p ∈ (M.graph.incident (.inl x)).filter H.badRoute) :
      ∃ c ∈ univ, p ∈ rows c := by
    obtain ⟨hit, bad⟩ := mem_filter.mp hp
    obtain ⟨c, hc, row⟩ := (M.graph.incident_rows (.inl x) p).mp hit
    exact ⟨c, hc, mem_filter.mpr ⟨row, bad⟩⟩
  have rowBound (c : C) : ∑ p ∈ rows c, full S D.weights p ≤
      (if x ∈ H.used c then (1:ℝ) else 0) + cost := by
    by_cases hit : x ∈ H.used c
    · have pp := (D.kernels c).cap_nn
      rw [ite_eq_left hit]
      exact ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => M.nonneg p).trans
        (M.upper (.inl x) c)).trans (le_add_of_nonneg_right (by unfold cost; positivity))
    rw [ite_eq_right hit, zero_add]
    refine le_trans (le_of_eq ?_) (D.avoid_cost H c ap bp (first c) (jump c) degree x hit)
    rw [← real_row S M.graph.closed (D.avoidWeights H) (D.avoid_symmetric H) x hx c]
    unfold rows
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold full avoidWeights
    split_ifs <;> rfl
  refine (protect_cover _ univ rows (full S D.weights) M.nonneg sub).trans
    ((sum_le_sum fun c _ => rowBound c).trans ?_)
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one, card_univ]
  exact add_le_add sites le_rfl

end
end TotalColoring.Oriented.System

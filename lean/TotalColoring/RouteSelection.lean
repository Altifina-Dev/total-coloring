import TotalColoring.RouteMenu
import TotalColoring.RouteEnds
import TotalColoring.SelectionProbabilityVertex

/-! Simultaneous marginal estimates for the actual paths from the
stopped walk. These concern the distribution of the selection process.
A further argument is needed to obtain simultaneous bounds in one run. -/

namespace TotalColoring.Oriented.System

open Finset Selection
noncomputable section

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} (D : System C S n (τ₁ / d) τ) (h : D.Link G X A j w θ B)

open scoped Classical in
def absent (x : V) : Finset C := univ.filter (fun c => ¬D.good c x)

theorem missing (x : V) (hx : x ∈ S) :
    (D.menu h).missedAt (.inl x) = D.absent x := by
  classical
  ext c
  rw [MenuData.missedAt, absent, mem_filter, mem_filter]
  exact and_congr_right (fun _ => D.missed_iff c x hx)

theorem realized (T : (D.menu h).Parameters R) (steps : ((D.menu h).toVacancyData T).SmallSteps)
    (htau : 0 ≤ τ) (endtime : (∑ i, T.sigma i) * Fintype.card C / d = 1 - T.epsilon / 8) :
    let M := D.menu h
    let W := M.toVacancyData T
    ∃ b : BitTable (Trial V C n) R,
      W.process.recipe.calibrated b ∧
      (∀ k ≤ R, ∀ x ∈ S, ∀ c, W.Bounds b k (.inl x) c) ∧
      (∀ q, W.selectedRate b q ≤ (∑ i, T.sigma i) / d * full S D.weights q) ∧
      ∀ x ∈ S, 1 - T.epsilon / 8 - τ - (W.badFactor + 1) * τ₁ -
        (∑ i, T.sigma i) * (D.absent x).card / d ≤
        ∑ q ∈ M.graph.incident (.inl x), W.selectedRate b q := by
  let M := D.menu h
  let W := M.toVacancyData T
  have real (x : V) (hx : x ∈ S) : Sum.inl x ∈ M.real :=
    mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨b, hb, vacancy, _⟩ := W.exists_process
  refine ⟨b, hb, fun k hk x hx c => vacancy k hk _ (real x hx) c, ?_, ?_⟩
  · intro q
    exact (W.selected_upper hb q).trans
      (mul_le_mul_of_nonneg_left (M.weight_bound q).2
        (div_nonneg (sum_nonneg fun i _ => (T.inc i).1) W.positive.le))
  · intro x hx
    refine M.selected_vertex T hb steps D.distinct htau endtime (.inl x) (real x hx) ?_
    rw [show M.missedAt (.inl x) = D.absent x from D.missing h x hx]
    exact le_rfl

end
end TotalColoring.Oriented.System

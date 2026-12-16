import MultiTotalNext.RoundSets
import MultiTotal.Simple
import TotalColoring.RestoreCandidates

/-! Count the remaining helper edges for a switch at a paired pad.
The candidate pairs come from the simple support of the remaining
original virtual names. Only the short-side stars need injectivity
to transfer the lower bound. Parallel names elsewhere are allowed. -/

namespace MultiTotal.Stage

open Finset Factor TotalColoring.Restore
open scoped Classical
noncomputable section

variable {V E B : Type} [Fintype V] (G : Graph V E) (T : Finset E)

theorem candidate_neighbors [DecidableEq V] (z : V) (L : Finset V)
    (cross : ∀ e ∈ G.star T z, G.other z e ∈ L)
    (simple : Set.InjOn (G.other z) ↑(G.star T z)) :
    (G.star T z).card ≤ ((G.view T).neighborFinset z ∩ L).card := by
  refine card_le_card_of_injOn (G.other z) ?_ simple
  intro e he
  refine mem_inter.mpr ⟨?_,cross e he⟩
  obtain ⟨ht,inc⟩ := G.mem_star.mp he
  refine (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨e,ht,?_⟩
  by_cases ha : G.a e = z
  · exact .inl ⟨ha, by simp [Graph.other, ha]⟩
  · exact .inr ⟨by simp [Graph.other, ha],inc.resolve_left ha⟩

theorem candidate_area {d N n : ℕ} {γ : ℝ} (dp : 0 < d) (gp : 0 < γ)
    (area : 8 ≤ (N:ℝ)*γ) (size : 900*N*d ≤ n) :
    8 * (d:ℝ)^2 < (n:ℝ) * (γ*d/3) := by
  have large : 900*(N:ℝ)*d ≤ (n:ℝ) := by exact_mod_cast size
  have low := mul_le_mul_of_nonneg_right large (show 0 ≤ γ*d/3 by positivity)
  have enough := mul_le_mul_of_nonneg_right area (sq_nonneg (d:ℝ))
  linarith only [low,enough,show 0 < (d:ℝ)^2 by positivity]

variable [DecidableEq V] (L Z : B → Finset V)

def candidate_edges (i : B) :=
  candidates (G.view T) (L i) (Z i)

theorem stage_candidates (q : V → ℕ) {C : Finset E} {d N : ℕ} {γ : ℝ}
    (sub : T ⊆ C) (cap : ∀ x, (G.star C x).card ≤ d)
    (dp : 0 < d) (gp : 0 < γ) (area : 8 ≤ (N:ℝ)*γ)
    (size : ∀ i, 900*N*d ≤ (Z i).card)
    (near : ∀ i, ∀ z ∈ Z i, γ*d/3 ≤ (G.star T z).card)
    (cross : ∀ i, ∀ z ∈ Z i, ∀ e ∈ G.star T z, G.other z e ∈ L i)
    (simple : ∀ i, ∀ z ∈ Z i, Set.InjOn (G.other z) ↑(G.star T z))
    (sl : ∀ i, (∑ x ∈ L i, q x) ≤ d) (sz : ∀ i, (∑ x ∈ Z i, q x) ≤ d) (i : B) :
    (∀ x, ((candidate_edges G T L Z i).filter fun e => e.1 = x).card ≤ d) ∧
    (∀ y, ((candidate_edges G T L Z i).filter fun e => e.2 = y).card ≤ d) ∧
    (∀ e ∈ candidate_edges G T L Z i, e.1 ∈ L i ∧ e.2 ∈ Z i ∧ (G.view T).Adj e.1 e.2) ∧
    (2*(∑ x ∈ L i, q x) + 2*(∑ x ∈ Z i, q x) + 4*d)*d < (candidate_edges G T L Z i).card := by
  refine candidates_ok (G.view T) (L i) (Z i) q ?_ (candidate_area dp gp area (size i))
    ?_ (sl i) (sz i)
  · intro x
    exact (view_degree G T x).trans ((card_le_card (filter_subset_filter _ sub)).trans (cap x))
  · intro z hz
    exact (near i z hz).trans (Nat.cast_le.mpr
      (candidate_neighbors G T z (L i) (cross i z hz) (simple i z hz)))

end
end MultiTotal.Stage

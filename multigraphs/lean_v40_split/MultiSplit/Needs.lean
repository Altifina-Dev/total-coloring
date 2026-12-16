import MultiSplit.Edges
import MultiSplit.Patterns
import MultiSplit.Margins

/-! Determine the number of saved edges needed at each high vertex. -/

namespace MultiTotal.Division.Plan

open Finset Factor
open scoped Classical
noncomputable section

variable {V E J : Type} [DecidableEq V] [DecidableEq E] [DecidableEq J]
  {G : Graph V E} {p k m N : ℕ} {z : ℝ} (P : Plan G J p) {A D : Finset E}

def need (D : Finset E) (m : ℕ) (x : V) :=
  if x ∈ P.W then m - (G.star D x).card else 0

theorem demands (kp : 0 < k) (zp : 0 < z)
    (low : b₀ p z ≤ m) (high : m ≤ k - b₀ p z)
    (ready : P.Ready A k z) (init : P.Initial A D k m N) (x : V) :
    (x ∈ P.W → (G.star D x).card + P.need D m x = m) ∧
    P.need D m x ≤ (P.bag A x).card ∧
    |(P.need D m x:ℝ) - ((m:ℝ)/k) * (P.bag A x).card| ≤ a₀ p := by
  by_cases hx : x ∈ P.W
  · have total := star_add G (P.apart A) x
    rw [P.pieces,ready.regular x (.inr hx),P.rows (P.in_R A),ite_eq_left hx] at total
    have nx : x ∉ P.X := disjoint_right.mp P.sep hx
    obtain ⟨le,fit,near⟩ := deficit kp zp low high total.symm (ready.many x hx) (init.degree x nx)
    rw [need,ite_eq_left hx]
    exact ⟨fun _ => by omega,fit,near⟩
  have empty : P.bag A x = ∅ := P.off (P.in_R A) hx
  simp [need,hx,empty,a₀_nonneg]

omit [DecidableEq V] [DecidableEq J] in
theorem capacity (ready : P.Ready A k z) (x : V) : (row P.v (P.saved A) x).card ≤ k := by
  have sub : row P.v (P.saved A) x ⊆ G.star A x := by
    intro e he
    simp only [row,mem_filter] at he
    obtain ⟨h,hx⟩ := he
    have ends := (P.reserve e (P.in_R A h)).1
    refine G.mem_star.mpr ⟨P.saved_sub A h,?_⟩
    unfold Graph.Inc
    unfold Graph.Joins at ends
    grind
  exact (card_le_card sub).trans (ready.bound x)

structure Selected (A D C : Finset E) (k m : ℕ) (z : ℝ) : Prop where
  sub : C ⊆ P.saved A
  exact_row : ∀ x ∈ P.W, (G.star D x).card + (row P.u C x).card = m
  sources : ∀ i, |((row P.u C i).card:ℝ) - ((m:ℝ)/k) * (P.bag A i).card| ≤ a₀ p
  reps : ∀ j, |((row P.v C j).card:ℝ) - ((m:ℝ)/k) * (row P.v (P.saved A) j).card| ≤ 1 + a₀ p/z
  pairs : ∀ i j, |((row P.v (row P.u C i) j).card:ℝ) -
    ((m:ℝ)/k) * (row P.v (P.bag A i) j).card| ≤ 1+a₀ p
  classes : ∀ x ∈ P.W, ∀ j,
    |(P.cl C x j:ℝ) - ((m:ℝ)/k) * P.cl (P.saved A) x j| ≤ 2^p+a₀ p

end
end MultiTotal.Division.Plan

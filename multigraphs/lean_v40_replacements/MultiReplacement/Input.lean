import MultiReplacement.Before

/-! The estimates apply to the graph on the surviving edge names. -/

namespace MultiTotal.Replacement

open Finset Attach
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {D R : Finset E} {W Z : Finset V} {S : I → Finset V}
    {p d μ k n : ℕ} {g θ θ₁ γ : ℝ}

theorem before (h : Residual.Remaining G D R W Z p d μ k n g)
    (sc : FinalStep.Scale μ p d θ θ₁ γ k) (pos : 1 ≤ p)
    (apart : Pairwise fun i j => Disjoint (S i) (S j))
    (many : ∀ i, 1/(10*(μ:ℝ))*p/8 ≤ (G.boundary (S i) ∩ D).card)
    (free : ∀ x ∈ W, x ∈ Odd.untouched S → x ∈ Z → ∀ i,
      0.8*(k:ℝ) ≤ ((Odd.away G (S i) x ∩ D).card:ℝ) ∨
      θ₁*p/20 ≤ ((Odd.away G (S i) x ∩ D).card:ℝ))
    (size : p ≤ n) (power : (μ:ℝ) ≤ g*k - 1 - 6*(d:ℝ)^((7:ℝ)/8)) :
    Before (G.spanning D) W (slice D R) S p d μ k n g θ θ₁ γ := by
  refine ⟨sc,pos,apart,?_,?_,?_,?_,?_,?_,?_,size,power⟩
  · intro x
    rw [G.spanning_deg]
    exact h.degree x
  · intro x y
    apply (Stage.bundle_spanning G D x y).trans
    rw [inter_comm]
    exact h.thin x y
  · intro x hx
    rw [G.spanning_deg]
    exact h.tiny x hx
  · intro i
    rw [restrict_boundary]
    exact many i
  · intro x hx hy i
    rw [G.spanning_deg,restrict_away]
    by_cases hz : x ∈ Z
    · exact Or.inr (free x hx hy hz i)
    · exact Or.inl (h.spare x hx hz)
  · intro x hx
    rw [G.spanning_deg,restrict_star G D h.marked]
    exact h.compensation x hx
  · intro Y sub few
    have eq := restrict_inside G D h.marked Y
    refine le_trans (le_of_eq ?_) (h.gap Y sub few)
    refine congrArg (fun m : ℕ => 2 * (m:ℝ)) (Eq.trans ?_ eq)
    apply congrArg Finset.card
    ext e
    simp only [mem_inter]

end
end MultiTotal.Replacement

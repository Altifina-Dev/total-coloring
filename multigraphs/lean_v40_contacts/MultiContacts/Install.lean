import MultiReplacement.Theorem

/-! Vertices isolated by deleting padding can be taken out of
the regular set. Thus the incidence test is needed only at live
vertices that retain some edge. -/

namespace MultiTotal.Replacement

open Finset Attach
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype I] {G : Graph V E}
    {D R : Finset E} {W Z : Finset V} {S : I → Finset V}
    {p d μ k n : ℕ} {g θ θ₁ γ η : ℝ}

theorem on_subset {F : Finset E} (h : Residual.Remaining G D R W Z p d μ k n g)
    (sub : F ⊆ D) (sc : FinalStep.Scale μ p d θ θ₁ γ k) (localScale : Attach.Scale p d θ γ η)
    (apart : Pairwise fun i j => Disjoint (S i) (S j))
    (many : ∀ i, 1/(10*(μ:ℝ))*p/8 ≤ (G.boundary (S i) ∩ F).card)
    (free : ∀ x, (G.star F x).Nonempty → x ∈ Odd.untouched S → x ∈ Z → ∀ i,
      0.8*(k:ℝ) ≤ ((Odd.away G (S i) x ∩ F).card:ℝ) ∨
      θ₁*p/20 ≤ ((Odd.away G (S i) x ∩ F).card:ℝ))
    (size : p ≤ n) (power : (μ:ℝ) ≤ g*k - 1 - 6*(d:ℝ)^((7:ℝ)/8))
    (parts : ∀ i, Branch G F (S i) p d η) :
    Colored (G.spanning F) S p θ ∧ ∃ c : E → Fin p, ∀ x, Set.InjOn c (G.star F x) := by
  let W' := W.filter fun x => (G.star F x).Nonempty
  have rest := h.restrict (W' := W') sub (filter_subset _ _) (by
    intro x hx out
    exact not_nonempty_iff_eq_empty.mp fun he => out (mem_filter.mpr ⟨hx,he⟩))
  exact assemble_late rest sc localScale apart many
    (fun x mem => free x (mem_filter.mp mem).2) size power parts

end
end MultiTotal.Replacement

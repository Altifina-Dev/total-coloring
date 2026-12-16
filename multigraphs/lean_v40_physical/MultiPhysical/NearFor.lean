import MultiPhysical.Near

/-! Transport the two neighborhood estimates across the equality
instances used for the same compressed point type. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host Inputs Restriction Prepare
open scoped Classical
noncomputable section

variable {V₀ E₁ : Type} [Fintype E₁] [DecidableEq E₁]
    {G₀ : Graph V₀ E₁} {R₀ : Finset E₁} {u : ℝ} {live : Finset V₀}

variable {V E I J W E₀ : Type} {P : Parts I V} {G : Graph V E}
    [Fintype V] [Fintype E] [DecidableEq V] [Fintype W] [Fintype J] [DecidableEq E₀]
    {μ d p t N : ℕ} {θ δ η b : ℝ} {C : Grouping P J} {B : Packing C G μ d θ}
    {H : Graph (V ⊕ W) E₀} {A : Finset E₀} {S : Support C G H A d}
    (R : Setup B S p) {f : V₀ → B.Point W}

private abbrev decidePoint (B : Packing C G μ d θ) (W : Type) :
    DecidableEq (B.Point W) := inferInstance

variable [inst : DecidableEq (B.Point W)]

variable {K K' : Type} {L Z : K → Finset (B.Point W)} {Y Y' : K' → Finset (B.Point W)}
    {X : Finset (Finset (B.Point W))} {O : Finset ↥A}
    {M : Fin t → Finset ↥A} {D F : Fin t → Finset (B.Point W × B.Point W)}
    (h : Estimates R.frame L Z Y Y' X R.neighborhoods O N δ η b M D F)
    {a : B.Point W → ℝ}

include h

theorem near_for {U : Finset (B.Point W)} (sub : U ⊆ R.regularSet)
    (eq : ∀ x ∈ U, a x = misses (S.graph B) M D F {x}) (y : B.Point W) :
    (∑ x ∈ GroupBalance.neighbors (S.graph B) U y, a x) ≤ (100+100/δ)*d/N := by
  have E := Subsingleton.elim inst (decidePoint B W)
  subst inst
  exact near R h sub eq y

theorem old_for (inj : Set.InjOn f (↑live : Set V₀))
    (eq : ∀ x ∈ live.image f, a x = misses (S.graph B) M D F {x})
    (sub : live.image f ⊆ R.regularSet)
    (links : ∀ x, ∀ y ∈ live, (R₀ ∩ G₀.bundle x y).Nonempty →
      ((S.graph B).view univ).Adj (f x) (f y)) :
    ∀ x, ∃ T : Finset V₀, T ⊆ live ∧
      (∀ y ∈ live, Walk.actual G₀ R₀ u x y ≠ 0 → y ∈ T) ∧
      (∑ y ∈ T, a (f y)) ≤ (100+100/δ)*d/N := by
  have E := Subsingleton.elim inst (decidePoint B W)
  subst inst
  exact old R h inj eq (projected_test R sub links)

end
end MultiTotal.Physical

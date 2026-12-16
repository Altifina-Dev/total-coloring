import MultiAttach.Choose
import MultiAttach.Branch

/-! Sufficient tests on the uncolored edge names before any
identifications. The marked subset is the surviving reserve. -/

namespace MultiTotal.Attach

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (D R : Finset E) (S : I → Finset V)
    {p d : ℕ} {θ γ η β k loss : ℝ}

structure Input (p d : ℕ) (θ γ η β k loss : ℝ) : Prop where
  scale : Scale p d θ γ η
  apart : Pairwise fun i j => Disjoint (S i) (S j)
  thin : G.mu ≤ 2
  degree : ∀ x ∈ Odd.untouched S, (G.star D x).card + 1 ≤ p
  marked : R ⊆ D
  compensation : ∀ x ∈ Odd.untouched S,
    k - loss ≤ (p:ℝ) - (G.star D x).card + (G.star R x).card
  gap : ∀ U ⊆ Odd.untouched S, U.card < p →
    2*((G.inside U ∩ R).card:ℝ) ≤ (1-β/2)*k*U.card
  power : 2 ≤ β*k/2 - loss
  nonneg : 0 ≤ (1-β/2)*k
  small : k - loss ≤ p
  free : ∀ i, (p:ℝ)/50 ≤ (G.boundary (S i) ∩ D).card → ∀ x ∈ Odd.untouched S,
    4*θ*p ≤ (p:ℝ) - (G.star D x).card ∨
      12*θ*p ≤ ((Odd.away G (S i) x ∩ D).card:ℝ)
  parts : ∀ i, Branch G D (S i) p d η

variable {G D R S}

theorem Scale.positive (sc : Scale p d θ γ η) : 1 ≤ p := by
  have pos : 0 < (p:ℝ) := by linarith only [sc.large,sc.pal]
  exact Nat.cast_pos.mp pos

omit [Fintype I] in
theorem Input.before (h : Input G D R S p d θ γ η β k loss) : Before (G.spanning D) S p θ := by
  refine ⟨h.scale.positive,h.scale.small,h.scale.room,h.apart,?_,?_,?_,?_⟩
  · intro x hx
    rw [G.spanning_deg]
    exact h.degree x hx
  · intro x _ y _
    exact ((G.spanning D).bundle_le x y).trans ((G.spanning_mu D).trans h.thin)
  · refine ⟨slice D R,k,loss,β,⟨?_,?_,h.power⟩,h.nonneg,h.small⟩
    · intro x hx
      rw [Odd.slack,G.spanning_deg,restrict_star G D h.marked]
      exact h.compensation x hx
    · intro U sub few
      have eq := restrict_inside G D h.marked U
      refine le_trans (le_of_eq ?_) (h.gap U sub few)
      refine congrArg (fun n : ℕ => 2 * (n:ℝ)) (Eq.trans ?_ eq)
      apply congrArg Finset.card
      ext e
      simp only [mem_inter]
  · intro i many x hx
    rw [restrict_boundary] at many
    rw [Odd.free,Odd.slack,G.spanning_deg,restrict_away]
    exact h.free i many x hx

theorem Input.assemble (h : Input G D R S p d θ γ η β k loss) :
    Colored (G.spanning D) S p θ :=
  h.before.attach (fun i => (h.parts i).ready h.scale)

theorem Input.color (h : Input G D R S p d θ γ η β k loss) :
    ∃ c : E → Fin p, ∀ x, Set.InjOn c (G.star D x) := by
  obtain ⟨c,ok⟩ := h.assemble.original
  exact ⟨_,extend_proper G D c ⟨0,h.scale.positive⟩ ok⟩

end
end MultiTotal.Attach

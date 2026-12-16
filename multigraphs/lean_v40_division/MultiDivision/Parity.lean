import MultiDivision.Quota
import MultiDivision.OrdinaryPhysical

/-! Theorem 5.6(3) for the actual numbers of vertices hit by
the merged colors. An ordinary part of size at least q/2 needs
only the trivial bound for the upper estimate. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk Bits Attach TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype V] [Fintype E] [Fintype J] {G : Graph V E}
    [DecidableRel G.underlying.Adj] {P : Parts I V} {small : I → Prop}
    {d p r : ℕ} {θ : ℝ} {D R : Finset E}

def ParityBounds (G : Graph V E) [DecidableRel G.underlying.Adj] (P : Parts I V)
    (small : I → Prop) (d : ℕ) (θ : ℝ) (A : (G.spanning R).Painting (Fin r ⊕ Fin p)) : Prop :=
  ∀ i, P.opposite i = i →
    let T := Ordinary.columns (P.part i).card (A.coverage (P.part i))
    ((small i ∨ r+p ≤ 2*(P.part i).card) → T.card ≤ 2*(P.part i).card) ∧
    (small i → Visible G P d i → θ/100000*p/2 ≤ (T.card:ℝ))

variable {B F : J → Type} [∀ j, Fintype (B j)] [∀ j, Fintype (F j)]
    {loc : V → Option (Σ i, B i)} {sep : Separate (G.spanning D) loc}
    {K : ∀ i, Graph (B i) (F i)} {U : J → Finset V}

set_option maxHeartbeats 1500000 in
theorem parity_bounds (pal : r+p = d+2)
    (all : ∀ i, Pick G P small d θ i → ∃ l, U l = P.part i ∪ P.part (P.opposite i))
    (parts : ∀ l, part loc l = U l)
    (data : ∀ l, Model (K l) p ((G.spanning D).boundary (U l)).card
      (load (G.spanning D) loc l) (θ/100000))
    (M : (assemble (G.spanning D) loc sep K).Painting (Fin p))
    (A : (G.spanning R).Painting (Fin r ⊕ Fin p))
    (fresh : ∀ x c, A.hit (.inr c) x ↔ (expand M).hit c x)
    (tests : ∀ i, small i → P.opposite i = i →
      Quota G D (P.part i) (r+p) p (θ/100000) ∧
      (Visible G P d i → (p:ℝ)/50 ≤ (((G.spanning D).boundary (P.part i)).card:ℝ))) :
    ParityBounds G P small d θ A := by
  intro i fixed T
  have auto (large : r+p ≤ 2*(P.part i).card) : T.card ≤ 2*(P.part i).card :=
    Ordinary.automatic _ _ (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; exact large)
  by_cases h : Pick G P small d θ i
  · obtain ⟨l,hl⟩ := all i h
    rw [fixed,union_idempotent] at hl
    have model := data l
    rw [hl] at model
    obtain ⟨quota,visible⟩ := tests i h.1 fixed
    obtain ⟨lo,hi⟩ := quota_bound fresh ((parts l).trans hl) model (by
      rw [Fintype.card_fin]; exact quota)
    exact ⟨fun _ => lo,fun _ vis => hi (visible vis)⟩
  refine ⟨?_,fun small' vis => (h ⟨small',.inl ⟨fixed,.inr vis⟩⟩).elim⟩
  rintro (sm | high)
  · apply auto
    rw [pal]
    exact le_of_not_gt fun low => h ⟨sm,.inl ⟨fixed,.inl low⟩⟩
  · exact auto high

end
end MultiTotal.Stage

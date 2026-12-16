import MultiInc.After
import MultiContacts.Pick

/-! On each side the signed discrepancy is either unchanged
or has the new estimates for a traded pair. -/

namespace MultiTotal.FixedTrade

open Stage
open Finset Graph TotalColoring.Host
open scoped Classical

variable {V E I : Type} {G : Graph V E} [DecidableRel G.underlying.Adj]
    {small : I → Prop} {p d : ℕ} {θ₂ t g : ℝ}

theorem posttrade {D J C L : Type} [Fintype C] [Fintype L] {K : Graph V D}
    {M N : K.Painting (C ⊕ L)} {O : Finset V} (P : Parts I V) (rep : J → I)
    (pairs : ∀ j, P.opposite (rep j) ≠ rep j)
    (result : Trade.Result M N O (P.part ∘ rep) (P.part ∘ P.opposite ∘ rep)
      (difference P ∘ rep) (fun j => Walk.width (P.part (rep j)) (P.part (P.opposite (rep j))))
      p d (θ₂) g)
    (old : ∀ i, P.opposite i ≠ i →
      ((∀ j, i ≠ rep j ∧ i ≠ P.opposite (rep j)) → small i → Contacts.Visible G P t d i →
        θ₂*p/2 ≤ Trade.mass (M.offset (P.part i) (P.part (P.opposite i)) (difference P i)))) :
    (∀ i c, N.coverage (P.part i) c ≤ M.coverage (P.part i) c + 1) ∧
    (∀ i, P.opposite i = i → ∀ c, N.coverage (P.part i) c = M.coverage (P.part i) c) ∧
    ∀ i, P.opposite i ≠ i →
      (N.offset (P.part i) (P.part (P.opposite i)) (difference P i) =
        M.offset (P.part i) (P.part (P.opposite i)) (difference P i) ∨
        Trade.bounds (N.offset (P.part i) (P.part (P.opposite i)) (difference P i)) d
          (Walk.width (P.part i) (P.part (P.opposite i))) g ∧
        Trade.mass (N.offset (P.part i) (P.part (P.opposite i)) (difference P i)) < 3*θ₂*p) ∧
      (small i → Contacts.Visible G P t d i →
        θ₂*p/2 ≤ Trade.mass (N.offset (P.part i) (P.part (P.opposite i)) (difference P i))) := by
  have listed (i : I) : (∃ j, i = rep j ∨ i = P.opposite (rep j)) ∨
      ∀ j, i ≠ rep j ∧ i ≠ P.opposite (rep j) := by
    by_cases h : ∃ j, i = rep j ∨ i = P.opposite (rep j)
    · exact .inl h
    exact .inr fun j => ⟨fun e => h ⟨j,.inl e⟩,fun e => h ⟨j,.inr e⟩⟩
  have same (i : I) (off : ∀ j, i ≠ rep j ∧ i ≠ P.opposite (rep j)) :
      ∀ c, N.coverage (P.part i) c = M.coverage (P.part i) c := by
    refine result.outside _ (fun x hx j ht => ?_)
    rcases mem_union.mp ht with ha | hb
    · exact (off j).1 (P.unique hx ha)
    · exact (off j).2 (P.unique hx hb)
  refine ⟨?_,?_,?_⟩
  · intro i c
    rcases listed i with ⟨j,rfl | rfl⟩ | off
    · exact ((result.sides j).1 c).1
    · exact ((result.sides j).2 c).1
    · rw [same i off]
      exact Nat.le_succ _
  · intro i fixed
    refine same i (fun j => ?_)
    constructor
    · rintro rfl
      exact pairs j fixed
    · rintro rfl
      rw [P.inv] at fixed
      exact pairs j fixed.symm
  · intro i pair
    rcases listed i with ⟨j,rfl | rfl⟩ | off
    · exact ⟨.inr ⟨(result.changed j).1,(result.changed j).2.2.1⟩,fun _ _ => (result.changed j).2.1⟩
    · rw [opposite_bounds,opposite_mass]
      exact ⟨.inr ⟨(result.changed j).1,(result.changed j).2.2.1⟩,fun _ _ => (result.changed j).2.1⟩
    · have other (j : J) : P.opposite i ≠ rep j ∧ P.opposite i ≠ P.opposite (rep j) := by
        refine ⟨fun e => (off j).2 ?_,fun e => (off j).1 (P.inv.injective e)⟩
        rw [← e,P.inv]
      have eq : N.offset (P.part i) (P.part (P.opposite i)) (difference P i) =
          M.offset (P.part i) (P.part (P.opposite i)) (difference P i) := by
        funext c
        rw [Painting.offset,Painting.offset,same i off,same _ other]
      rw [eq]
      exact ⟨.inl rfl,old i pair off⟩

end MultiTotal.FixedTrade

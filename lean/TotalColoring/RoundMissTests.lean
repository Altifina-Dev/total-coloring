import TotalColoring.RoundLoss
import TotalColoring.RoundBoth

/-! A loss test reads a component only when the tested set contains a
vertex missed by at least one of the two matchings. A single component
can affect only tests containing one of its vertices. -/

namespace TotalColoring.Round

open Finset SimpleGraph
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

theorem loss_tests (A B : SimpleGraph X) [Fintype (chain A B).ConnectedComponent]
    [DecidableEq (chain A B).ConnectedComponent] (ha : Thin A) (hb : Thin B) {d p : ℕ}
    (T : Finset (Finset X)) (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p)
    (size : ∀ c : (chain A B).ConnectedComponent, (univ.filter fun z => mark A B z = c).card ≤ d ^ 9)
    {C : ℝ} (hc : 2 ≤ C) (cap : ∀ S ∈ T, losses A S + losses B S ≤ C * d) :
    ∃ U, Tests d (p + 9) C T U (fun S f => losses (merge A B f) S) := by
  let U (S : Finset X) := (S.filter fun x => free A x ∨ free B x).image (mark A B)
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro S hs
    have sub : (S.filter fun x => free A x ∨ free B x) ⊆ S.filter (free A) ∪ S.filter (free B) := by
      intro x hx
      obtain ⟨mem, h⟩ := mem_filter.mp hx
      exact mem_union.mpr (h.imp (fun a => mem_filter.mpr ⟨mem, a⟩)
        (fun b => mem_filter.mpr ⟨mem, b⟩))
    have bound : (U S).card ≤ (S.filter (free A)).card + (S.filter (free B)).card :=
      card_image_le.trans ((card_le_card sub).trans (card_union_le _ _))
    apply le_trans _ (cap S hs)
    unfold losses
    exact_mod_cast bound
  · intro c
    let V := univ.filter fun z => mark A B z = c
    let row (x : X) := T.filter fun S => x ∈ S
    have sub : (T.filter fun S => c ∈ U S) ⊆ V.biUnion row := by
      intro S hs
      obtain ⟨mem, h⟩ := mem_filter.mp hs
      obtain ⟨x, hx, eq⟩ := mem_image.mp h
      exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, eq⟩,
        mem_filter.mpr ⟨mem, (mem_filter.mp hx).1⟩⟩
    calc
      _ ≤ ∑ x ∈ V, (row x).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _x ∈ V, d ^ p := sum_le_sum fun x _ => few x
      _ ≤ d ^ (p + 9) := by
        rw [sum_const, smul_eq_mul, pow_add, mul_comm]
        exact Nat.mul_le_mul_left _ (size c)
  · intro S _ f g agree
    unfold losses
    apply congrArg (fun R : Finset X => (R.card : ℝ))
    ext x
    rw [mem_filter, mem_filter, free_merge, free_merge]
    refine and_congr_right fun hx => ?_
    by_cases active : free A x ∨ free B x
    · have h := agree (mark A B x) (mem_image_of_mem _ (mem_filter.mpr ⟨hx, active⟩))
      rw [h]
    · simp [(not_or.mp active).1, (not_or.mp active).2]
  · intro S _ c _ f g agree
    exact (loss_change A B ha hb S c f g agree).trans hc

end TotalColoring.Round

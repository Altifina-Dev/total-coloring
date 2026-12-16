import MultiTransition.Wall

/-! The additive cost of testing each connected set is paid at
most once per cell. The term proportional to the initial cut
is paid just once for the entire union. -/

namespace MultiTotal.Transition

open Finset Division
open scoped Classical
noncomputable section

variable {V E J : Type} {G : Graph V E} {p : ℕ} (P : Plan G J p)
    [DecidableEq J] {d j : ℕ} {u r : ℝ} {M F A : Finset E}

theorem components (un : 0 ≤ u)
    (test : ∀ I : Finset J, I.Nonempty → I.card ≤ j → Joined P I →
      |P.wall M I - r * P.wall F I| ≤ u * (1 + P.wall A I/d))
    (I : Finset J) (small : I.card ≤ j) :
    |P.wall M I - r * P.wall F I| ≤ u * (I.card + P.wall A I/d) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases eq_empty_or_nonempty I with rfl | ne
    · simp [Plan.wall]
    by_cases ok : Joined P I
    · exact (test I ne small ok).trans (mul_le_mul_of_nonneg_left
        (add_le_add (by exact_mod_cast (show 1 ≤ I.card from card_pos.mpr ne)) le_rfl) un)
    unfold Joined at ok
    push Not at ok
    obtain ⟨U,W,nu,nw,dis,rfl,apart⟩ := ok
    have hu : U ⊂ U ∪ W := by
      refine ⟨subset_union_left,fun h => ?_⟩
      obtain ⟨x,hx⟩ := nw
      exact disjoint_left.mp dis (h (mem_union_right _ hx)) hx
    have hw : W ⊂ U ∪ W := by
      refine ⟨subset_union_right,fun h => ?_⟩
      obtain ⟨x,hx⟩ := nu
      exact disjoint_left.mp dis hx (h (mem_union_left _ hx))
    have l := ih U hu ((card_le_card hu.1).trans small)
    have z := ih W hw ((card_le_card hw.1).trans small)
    rw [wall_add P M dis apart,wall_add P F dis apart,wall_add P A dis apart,
      card_union_of_disjoint dis,Nat.cast_add,mul_add,add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add l z).trans_eq (by ring))

end
end MultiTotal.Transition

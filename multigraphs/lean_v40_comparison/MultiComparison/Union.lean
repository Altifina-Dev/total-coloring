import MultiFactors.Ground

/-! Exterior density for a union of copies. Every original edge
has a single tag. Summing by that tag counts each name once,
including distinct parallel names. -/

namespace MultiTotal.Division.Frame

open Finset
open scoped Classical

variable {V E J C : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype C]
    {G : Graph V E} {p : ℕ} {P : Plan G J p} (T : Frame P C)

theorem outer_union (β : ℝ)
    (internal : ∀ e ∈ T.A, T.tag (G.a e) = T.tag (G.b e))
    (gap : ∀ c : C, ∀ S ⊆ P.X \ T.pad, S.card ≤ T.n → (∀ x ∈ S, T.tag x = c) →
      2*((G.inside S ∩ T.A).card:ℝ) ≤ (1-β)*T.D*S.card)
    (small : 2*T.g ≤ β) :
    ∀ S ⊆ P.X \ T.pad, S.card ≤ T.n →
      2*((G.inside S ∩ T.A).card:ℝ) ≤ (1-2*T.g)*T.D*S.card := by
  intro S sub size
  let U (c : C) := S.filter fun x => T.tag x = c
  have vertices : S.card = ∑ c, (U c).card :=
    card_eq_sum_card_fiberwise (f := T.tag) (t := univ) (fun _ _ => mem_univ _)
  have by_tag (c : C) : G.inside (U c) ∩ T.A =
      (G.inside S ∩ T.A).filter fun e => T.tag (G.a e) = c := by
    ext e
    by_cases he : e ∈ T.A
    · simp [Graph.inside,U,he,internal e he,and_assoc,and_left_comm,and_comm]
    · simp [he]
  have edges : (G.inside S ∩ T.A).card = ∑ c, (G.inside (U c) ∩ T.A).card := by
    simp only [by_tag]
    exact card_eq_sum_card_fiberwise (f := fun e => T.tag (G.a e)) (t := univ)
      (fun _ _ => mem_univ _)
  refine le_trans (b := (1-β)*T.D*S.card) ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left small _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _))
  rw [edges,vertices,Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum]
  exact sum_le_sum fun c _ => gap c (U c) ((filter_subset _ _).trans sub)
    ((card_filter_le _ _).trans size) (fun _ hx => (mem_filter.mp hx).2)

end MultiTotal.Division.Frame

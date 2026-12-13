import TotalColoring.StagesData

/-! Concatenate one stage of matchings and the restrictions of the
remaining stages to one copy. Miss counts add under this indexing. -/

namespace TotalColoring.Stages

open Finset Split Round Restore
open scoped Classical
noncomputable section

variable {V : Type} {d r s : ℕ}

def joined (i : Copies d) (J : Fin r → SimpleGraph V)
    (M : Fin s → SimpleGraph (Copies d × V)) : Fin (r + s) → SimpleGraph V :=
  Sum.elim J (restrict i ∘ M) ∘ finSumFinEquiv.symm

theorem joined_left (i : Copies d) (J : Fin r → SimpleGraph V)
    (M : Fin s → SimpleGraph (Copies d × V)) (j : Fin r) :
    joined i J M (finSumFinEquiv (.inl j)) = J j := by
  unfold joined
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  rfl

theorem joined_right (i : Copies d) (J : Fin r → SimpleGraph V)
    (M : Fin s → SimpleGraph (Copies d × V)) (j : Fin s) :
    joined i J M (finSumFinEquiv (.inr j)) = restrict i (M j) := by
  unfold joined
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  rfl

theorem joined_mem (i : Copies d) (J : Fin r → SimpleGraph V)
    (M : Fin s → SimpleGraph (Copies d × V)) (j : Fin (r + s)) :
    (∃ k, joined i J M j = J k) ∨ ∃ k, joined i J M j = restrict i (M k) := by
  obtain ⟨k, rfl⟩ := (@finSumFinEquiv r s).surjective j
  cases k with
  | inl k => exact .inl ⟨k, joined_left i J M k⟩
  | inr k => exact .inr ⟨k, joined_right i J M k⟩

theorem requests_joined (i : Copies d) (J : Fin r → SimpleGraph V)
    (M : Fin s → SimpleGraph (Copies d × V)) (x : V) :
    requests (joined i J M) x = requests J x + requests (restrict i ∘ M) x := by
  simp only [requests, card_filter]
  rw [← (@finSumFinEquiv r s).sum_comp, Fintype.sum_sum_type]
  simp only [joined_left, joined_right, Function.comp_apply]

theorem joined_cover [Fintype V] {G : SimpleGraph V} {A : Finset (Finset V)}
    {N j t : ℕ} {L : ℝ} {J : Fin r → SimpleGraph V}
    (h : Picked G A d N j t r L J) (i : Copies d)
    (M : Fin s → SimpleGraph (Copies d × V)) (x y : V) :
    (selected (joined i J M)).Adj x y → G.Adj x y ∨ (selected M).Adj (i, x) (i, y) := by
  rintro ⟨k, adj⟩
  rcases joined_mem i J M k with ⟨l, eq⟩ | ⟨l, eq⟩
  · rw [eq] at adj
    exact .inl ((h.1 l).1 adj)
  · rw [eq] at adj
    exact .inr ⟨l, adj⟩

end
end TotalColoring.Stages

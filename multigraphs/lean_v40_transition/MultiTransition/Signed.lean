import MultiFactors.Signs
import MultiTotalNext.RoundReserve

/-! The selected names inherit the signed estimate from rounding.
Removing those names from the current host subtracts their full
signed incidence count, including any parallel names. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical

variable {V E J C : Type} {G : Graph V E} {p : ℕ} [Fintype V] [DecidableEq E]

theorem signed_sub (P : Plan G J p) {A M : Finset E} (sub : M ⊆ A) (i : J) :
    P.signed (A \ M) i = P.signed A i - P.signed M i := by
  rw [eq_sub_iff_add_eq]
  unfold Plan.signed
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hit : x ∉ P.W ∧ P.cell x = some i
  · simp only [ite_eq_left hit,← mul_add,← Nat.cast_add,Factor.star_sub G sub x]
  · simp [hit]

variable [DecidableEq V] [Fintype E] {P : Plan G J p} {T : Frame P C}
    {k q N : ℕ} {A : Finset E} {F : Fin q → Finset E}
    {H : Finset (Finset V)} {W U : Finset (Finset E)}

theorem signed_selection (s : T.Selection F k N H W U) (h : T.Supply A F k)
    (i : J) (ne : (part P i false).Nonempty)
    (l : part P i true ∈ H) (r : part P i false ∈ H) :
    |P.signed (univ.biUnion s.kept) i -
      (1-1/(T.n:ℝ))/k * P.signed (univ.biUnion F) i| ≤ 34*err T.D :=
  s.signs h i ne l r

end MultiTotal.Transition

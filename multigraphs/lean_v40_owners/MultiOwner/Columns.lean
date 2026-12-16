import MultiOwner.Forbidden
import MultiOwner.Limits

/-! Exterior colors forbid vertices by adjacency and boundary
edge colors by incidence. For an exposed small core only the
colors that passed the explicit exclusion test are used. -/

namespace MultiTotal.Owners

open Finset
open scoped Classical
noncomputable section

variable {V E C X : Type} [Fintype X] [Fintype C] [DecidableEq C]
    (G : Graph V E) [DecidableRel G.underlying.Adj] {R : Finset E}
    (A : (G.spanning R).Painting C) {O : Finset V} (f : ↥O → C)
    (S : Finset V) (slots : X → C) {d : ℕ} {α g z l ρ ν : ℝ}

/-- The alternatives are tight, unexposed small, and exposed small. -/
def PartTest (d : ℕ) (z l ρ ν : ℝ) : Prop :=
  ((1-2*ρ)*d ≤ (Fintype.card X : ℝ) ∧
    (∀ i, (A.coverage S i : ℝ) ≤ 101*z*d) ∧
    ∀ i, Bits.reached G.underlying f S i ≤ (1-l+2*ν)*d) ∨
  ((∀ i, (A.coverage S i : ℝ) ≤ 2*z*d) ∧
    ∀ i, Bits.reached G.underlying f S i ≤ (0.4+2*ν)*d) ∨
  ∀ y, ((S.filter fun v => slots y ∈ forbidden G A f v).card : ℝ) ≤ d/100

theorem column_room (h : Limits α g z l ρ ν)
    (size : 0.48*d ≤ (Fintype.card X : ℝ))
    (test : PartTest G A f S slots d z l ρ ν) (y : X) :
    ((S.filter fun v => slots y ∈ forbidden G A f v).card : ℝ) + l/8*d ≤ Fintype.card X := by
  have loss := forbidden_color G A f S (slots y)
  have dn := Nat.cast_nonneg (α := ℝ) d
  rcases test with ⟨high,edge,outer⟩ | ⟨edge,outer⟩ | few
  · linarith only [high,edge (slots y),outer (slots y),loss,mul_le_mul_of_nonneg_right h.tight dn]
  · linarith only [size,edge (slots y),outer (slots y),loss,mul_le_mul_of_nonneg_right h.small dn]
  · linarith only [size,few y,mul_le_mul_of_nonneg_right h.special dn]

end
end MultiTotal.Owners

import MultiGrouped.Layout
import MultiEntry.ReserveResult

/-! Reserve estimates for the original shores of a grouped core.
Projection preserves each load, so degree regularity determines the
center of the signed estimate even for unequal shores. -/

namespace MultiTotal.Accounting

open Finset Graph TotalColoring.Host Division.Frame
open scoped Classical

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}
    [Fintype V] [Fintype U] [Fintype J] [DecidableEq F] {p : ℕ}
    {B : Packing C G μ d θ} {S : Support C G H A d} (R : Setup B S p)
    {O : Finset ↥A} {k N j : ℕ} {z : ℝ}

private theorem full_shore (i : J) (b : Bool) :
    (∑ x ∈ part R.plan i b, (((S.graph B).star R.frame.A x).card:ℝ)) =
      Grouping.weight (P := P) G (if b then C.L i else C.R i) := by
  rw [R.part_eq]
  exact S.shore_load B i b

theorem group_shore (h : Entry.Reserved R.frame O k N j z) (dp : 0 < d)
    (i : J) (b : Bool) :
    |(∑ x ∈ part R.plan i b, (((S.graph B).star O x).card:ℝ)) -
      (k:ℝ)*(Grouping.weight (P := P) G (if b then C.L i else C.R i)/(d:ℝ)^2)*d| ≤
        d*(Real.log d)^3 := by
  have eq (w : ℝ) : (k:ℝ)*(w/(d:ℝ)^2)*d = (k:ℝ)/d*w := by
    have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
    field_simp
  rw [eq,← full_shore R i b]
  exact h.shore i b

theorem group_signed (h : Entry.Reserved R.frame O k N j z) (dp : 0 < d)
    (reg : ∀ x, G.deg x = d) (i : J) (hr : (C.R i).Nonempty) :
    |R.plan.signed O i - (k:ℝ)*(((C.L i).card:ℝ) - (C.R i).card)| ≤
      d*(Real.log d)^3 := by
  have eq : R.plan.signed R.frame.A i = (d:ℝ)*(((C.L i).card:ℝ) - (C.R i).card) := by
    rw [signed_eq,full_shore R,full_shore R]
    exact C.signed G reg i hr
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  have center : (k:ℝ)/d*R.plan.signed R.frame.A i =
      (k:ℝ)*(((C.L i).card:ℝ) - (C.R i).card) := by
    rw [eq,← mul_assoc,div_mul_cancel₀ _ pos.ne']
  rw [← center]
  exact h.signed i

theorem group_signed_sums (h : Entry.Reserved R.frame O k N j z) (dp : 0 < d)
    (reg : ∀ x, G.deg x = d) (i : J) (hr : (C.R i).Nonempty) :
    |(∑ x ∈ part R.plan i true, (((S.graph B).star O x).card:ℝ)) -
      (∑ x ∈ part R.plan i false, (((S.graph B).star O x).card:ℝ)) -
      (k:ℝ)*(((C.L i).card:ℝ) - (C.R i).card)| ≤ d*(Real.log d)^3 := by
  rw [← signed_eq]
  exact group_signed R h dp reg i hr

end MultiTotal.Accounting

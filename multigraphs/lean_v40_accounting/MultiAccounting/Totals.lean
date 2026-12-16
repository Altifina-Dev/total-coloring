import MultiAccounting.Group
import MultiAccounting.GroupReserve
import MultiInputs.Estimates

/-! The estimates on representatives in terms of actual grouped
part sizes and the total loads of original boundary incidences. -/

namespace MultiTotal.Accounting

open Finset Graph TotalColoring.Host Inputs Restriction Division Division.Frame
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}
    [Fintype V] [Fintype U] [Fintype J] [DecidableEq F] {p : ℕ}
    {B : Packing C G μ d θ} {S : Support C G H A d} (R : Setup B S p)

variable {t k N j : ℕ} {a z : ℝ} {M : Fin t → Finset ↥A}
    {D X : Fin t → Finset (B.Point U × B.Point U)} {O : Finset ↥A}

structure ReservedTotals (B : Packing C G μ d θ) (S : Support C G H A d)
    (O : Finset ↥A) (k : ℕ) : Prop where
  shore : ∀ i w, |(∑ x ∈ B.shore U i w, (((S.graph B).star O x).card:ℝ)) -
      (k:ℝ)*(Grouping.weight (P := P) G (if w then C.L i else C.R i)/(d:ℝ)^2)*d| ≤
        d*(Real.log d)^3
  signed : ∀ i, (C.R i).Nonempty →
    |(∑ x ∈ B.shore U i true, (((S.graph B).star O x).card:ℝ)) -
      (∑ x ∈ B.shore U i false, (((S.graph B).star O x).card:ℝ)) -
      (k:ℝ)*(((C.L i).card:ℝ) - (C.R i).card)| ≤ d*(Real.log d)^3

structure Grouped (B : Packing C G μ d θ) (S : Support C G H A d)
    (M : Fin t → Finset ↥A) (D X : Fin t → Finset (B.Point U × B.Point U))
    (a : ℝ) : Prop where
  single : ∀ i, P.opposite (C.head i) = C.head i →
    B.shore U i false = ∅ ∧
      misses (S.graph B) M D X (B.shore U i true) ≤ 1.4*(P.part (C.head i)).card
  paired : ∀ i, P.opposite (C.head i) ≠ C.head i →
    (B.shore U i false).Nonempty ∧
    misses (S.graph B) M D X (B.shore U i true) +
      misses (S.graph B) M D X (B.shore U i false) ≤
      2.9 * max ((P.part (C.head i)).card:ℝ) (P.part (P.opposite (C.head i))).card ∧
    (∀ c x y, (x,y) ∈ D c →
      (x ∈ B.shore U i true ↔ y ∈ B.shore U i false) ∧
      (x ∈ B.shore U i false ↔ y ∈ B.shore U i true)) ∧
    |hits (S.graph B) M (B.shore U i true) - hits (S.graph B) M (B.shore U i false) -
      t*(((P.part (C.head i)).card:ℝ) - (P.part (P.opposite (C.head i))).card)| ≤ 5*a*d

private def decision (B : Packing C G μ d θ) (U : Type) : DecidableEq (B.Point U) :=
  inferInstance

theorem reserved_totals [inst : DecidableEq (B.Point U)] (h : Entry.Reserved R.frame O k N j z)
    (dp : 0 < d) (reg : ∀ x, G.deg x = d) : ReservedTotals B S O k := by
  have eq : inst = decision B U := Subsingleton.elim _ _
  subst inst
  constructor
  · intro i w
    rw [← R.part_eq]
    exact group_shore R h dp i w
  · intro i hr
    rw [← R.part_eq,← R.part_eq]
    exact group_signed_sums R h dp reg i hr

variable {K K' : Type} {L Z : K → Finset (B.Point U)} {L' Z' : K' → Finset (B.Point U)}
    {δ η : ℝ} {Y T : Finset (Finset (B.Point U))}

theorem grouped [inst : DecidableEq (B.Point U)]
    (h : Estimates R.frame L Z L' Z' Y T O N δ η a M D X)
    (left : ∀ i, L i ⊆ R.frame.pad) (right : ∀ i, Z i ⊆ R.frame.pad)
    (ne : ∀ i, (P.part (P.opposite (C.head i))).Nonempty) :
    Grouped B S M D X a := by
  have eq : inst = decision B U := Subsingleton.elim _ _
  subst inst
  obtain ⟨_,_,r⟩ := h.results
  constructor
  · intro i hi
    rw [← R.part_eq,← R.part_eq]
    exact ordinary R r i hi
  · intro i hi
    rw [← R.part_eq,← R.part_eq]
    exact bipartite R h.family r
      (fun l => (left l).trans (R.pad_sub.trans subset_union_left))
      (fun l => (right l).trans (R.pad_sub.trans subset_union_left)) i hi (ne i)

end
end MultiTotal.Accounting

import TotalColoring.SplitEdges
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto

/-! Section 5. At a vertex, the outgoing requests account for all
edges requested in both directions. Only the remaining incoming
requests contribute to the deficit. -/

namespace TotalColoring.Restore

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]

def deficit (R : Finset (V × V)) (x : V) :=
  (R.filter fun e => e.2 = x ∧ (x, e.1) ∉ R).card

def remaining (G : SimpleGraph V) (R : Finset (V × V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x, y) ∉ R ∧ (y, x) ∉ R
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := h.1.ne rfl

instance remainingDecidable (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset (V × V)) :
    DecidableRel (remaining G R).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x y ∧ (x, y) ∉ R ∧ (y, x) ∉ R))

theorem deficit_le (R : Finset (V × V)) (S : Finset V) :
    ∑ x ∈ S, deficit R x ≤ (R.filter fun e => e.2 ∈ S).card := by
  rw [← sum_card_fiberwise_eq_card_filter R S Prod.snd]
  refine sum_le_sum fun x _ => card_le_card ?_
  intro e he
  exact mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.1⟩

theorem remaining_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset (V × V)) (sub : ∀ e ∈ R, G.Adj e.1 e.2) (x : V) :
    (remaining G R).degree x + (R.filter fun e => e.1 = x).card + deficit R x =
      G.degree x := by
  let out := R.filter fun e => e.1 = x
  let inc := R.filter fun e => e.2 = x ∧ (x, e.1) ∉ R
  let U := out.image Prod.snd
  let T := inc.image Prod.fst
  have hits (y : V) : y ∈ U ↔ (x, y) ∈ R := Split.mem_outgoing_image (E := R) x y
  have enters (y : V) : y ∈ T ↔ (y, x) ∈ R ∧ (x, y) ∉ R := by
    constructor
    · intro hy
      obtain ⟨e, he, rfl⟩ := mem_image.mp hy
      obtain ⟨h, eq, no⟩ := mem_filter.mp he
      rw [← eq] at no ⊢
      exact ⟨h, no⟩
    · exact fun h => mem_image.mpr ⟨(y, x), mem_filter.mpr ⟨h.1, rfl, h.2⟩, rfl⟩
  have cardU : U.card = out.card := by
    apply card_image_iff.mpr
    intro e he f hf eq
    simp only [mem_coe, out, mem_filter] at he hf
    exact Prod.ext (he.2.trans hf.2.symm) eq
  have cardT : T.card = inc.card := by
    apply card_image_iff.mpr
    intro e he f hf eq
    simp only [mem_coe, inc, mem_filter] at he hf
    exact Prod.ext eq (he.2.1.trans hf.2.1.symm)
  let N := (remaining G R).neighborFinset x
  have memN (y : V) : y ∈ N ↔ G.Adj x y ∧ (x, y) ∉ R ∧ (y, x) ∉ R :=
    (remaining G R).mem_neighborFinset x y
  have eq : G.neighborFinset x = N ∪ U ∪ T := by
    ext y
    rw [mem_neighborFinset, mem_union, mem_union, memN, hits, enters]
    have a : (x, y) ∈ R → G.Adj x y := fun h => sub (x, y) h
    have b : (y, x) ∈ R → G.Adj x y := fun h => (sub (y, x) h).symm
    tauto
  have sep : Disjoint N U :=
    disjoint_left.mpr fun y ny uy => ((memN y).mp ny).2.1 ((hits y).mp uy)
  have no : Disjoint (N ∪ U) T := by
    refine disjoint_left.mpr ?_
    intro y h hy
    obtain ⟨inY, outY⟩ := (enters y).mp hy
    rcases mem_union.mp h with hn | hu
    · exact ((memN y).mp hn).2.2 inY
    · exact outY ((hits y).mp hu)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, eq,
    card_union_of_disjoint no, card_union_of_disjoint sep, cardU, cardT]
  rfl

end TotalColoring.Restore

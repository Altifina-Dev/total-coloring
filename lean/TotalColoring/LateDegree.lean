import TotalColoring.SwitchPaint

/-! The late graph consists of the edges left by the early matchings.
At a vertex, removed neighbours correspond bijectively to the early
colours that cover that vertex. -/

namespace TotalColoring.Oriented.System.Classes

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V C : Type} {G : SimpleGraph V} (A : Classes G C)

def remainder : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ∀ c, ¬A.edge c x y
  symm.symm _ _ h := ⟨h.1.symm, fun c e => h.2 c (A.symm e)⟩
  loopless.irrefl _ h := h.1.ne rfl

instance remainderDecidable : DecidableRel A.remainder.Adj :=
  fun _ _ => Classical.propDecidable _

theorem remainder_adj (x y : V) :
    A.remainder.Adj x y ↔ G.Adj x y ∧ ∀ c, ¬A.edge c x y := Iff.rfl

theorem remainder_le_graph : A.remainder ≤ G := fun _ _ h => h.1

variable [Fintype V] [Fintype C] [DecidableRel G.Adj]

theorem remainder_degree (x : V) :
    A.remainder.degree x + Fintype.card C =
      G.degree x + (univ.filter fun c => A.free c x).card := by
  let used := univ.filter fun c => ¬A.free c x
  let covered (y : V) := ∃ c, A.edge c x y
  have hit (c : C) (hc : c ∈ used) : ∃ y, A.edge c x y := by
    by_contra no
    exact (mem_filter.mp hc).2 (fun y e => no ⟨y, e⟩)
  have count : used.card = ((G.neighborFinset x).filter covered).card := by
    apply card_bij (fun c hc => (hit c hc).choose)
    · intro c hc
      have edge := (hit c hc).choose_spec
      exact mem_filter.mpr ⟨by rw [mem_neighborFinset]; exact A.sub edge, c, edge⟩
    · intro c hc d hd eq
      exact A.color (hit c hc).choose_spec (eq.symm ▸ (hit d hd).choose_spec)
    · intro y hy
      obtain ⟨c, edge⟩ := (mem_filter.mp hy).2
      have hc : c ∈ used := mem_filter.mpr ⟨mem_univ _, fun free => free y edge⟩
      exact ⟨c, hc, A.unique (hit c hc).choose_spec edge⟩
  have left : ((G.neighborFinset x).filter fun y => ¬covered y) =
      A.remainder.neighborFinset x := by
    ext y
    simp [A.remainder_adj, covered]
  have edges := card_filter_add_card_filter_not (s := G.neighborFinset x) covered
  rw [← count, left, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at edges
  have colors : (univ.filter fun c => A.free c x).card + used.card = Fintype.card C :=
    (card_filter_add_card_filter_not (s := univ) (fun c => A.free c x)).trans card_univ
  omega

variable {p : ℕ}

theorem remainder_le_of_card (x : V) (balance : G.degree x + 2 = Fintype.card C + p)
    (one : (univ.filter fun c => A.free c x).card ≤ 1) :
    A.remainder.degree x + 1 ≤ p := by
  have degree := A.remainder_degree x
  omega

theorem remainder_le (x : V) (balance : G.degree x + 2 = Fintype.card C + p)
    (unique : ∀ a b, A.free a x → A.free b x → a = b) :
    A.remainder.degree x + 1 ≤ p := by
  apply A.remainder_le_of_card x balance
  exact card_le_one_iff.mpr fun {a b} ha hb =>
    unique a b (mem_filter.mp ha).2 (mem_filter.mp hb).2

theorem remainder_none (x : V) (balance : G.degree x + 2 = Fintype.card C + p)
    (blank : A.paint x = none) : A.remainder.degree x + 2 = p := by
  have empty : (univ.filter fun c => A.free c x) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro c hc
    have e : ∃ c, A.free c x := ⟨c, (mem_filter.mp hc).2⟩
    simp [paint, e] at blank
  have degree := A.remainder_degree x
  rw [empty, card_empty] at degree
  omega

end
end TotalColoring.Oriented.System.Classes

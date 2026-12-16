import MultiDistribution.Isolate

/-! Reduction of the matching polytope test to whole groups. -/

namespace MultiTotal.Distribution

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] [DecidableEq V]
  (G : Graph V E) (w : E → ℝ)

def bill (m : V → ℝ) (S : Finset V) := (∑ e ∈ G.boundary S, w e) + ∑ x ∈ S, m x

theorem deletion (wn : ∀ e, 0 ≤ w e) (S : Finset V) (x : V) :
    (∑ e ∈ G.boundary (S.erase x), w e) ≤
      (∑ e ∈ G.boundary S, w e) + ∑ e ∈ G.star univ x, w e := by
  have sub : G.boundary (S.erase x) ⊆ G.boundary S ∪ G.star univ x := by
    intro e he
    simp only [Graph.boundary,mem_filter,mem_erase,mem_union,Graph.mem_star,
      Graph.Inc,mem_univ,true_and] at he ⊢
    grind
  rw [← sum_union_inter]
  exact (sum_le_sum_of_subset_of_nonneg sub fun e _ _ => wn e).trans
    (le_add_of_nonneg_right (sum_nonneg fun e _ => wn e))

variable [Fintype V] [Fintype I] {M : Finset V} {B : I → Finset V} {b : V → ℝ}
  {a : I → V → V → ℝ} {m : V → ℝ} {δ : ℝ} (h : System M B b a m δ)

def Whole (B : I → Finset V) (S : Finset V) :=
  ∀ i, (B i ∩ S).Nonempty → B i ⊆ S

include h in
theorem System.reduce (wn : ∀ e, 0 ≤ w e)
    (degree : ∀ x, (∑ e ∈ G.star univ x, w e) + (∑ y, aggregate a x y) + m x = 1)
    (regular : ∀ S ⊆ M, S.Nonempty → 1 ≤ bill G w m S)
    (whole : ∀ S : Finset V, Odd S.card → Whole B S → (∃ i, B i ⊆ S) → 1 ≤ bill G w m S)
    (S : Finset V) (odd : Odd S.card) :
    1 ≤ (∑ e ∈ G.boundary S, w e) + crossing (aggregate a) S + ∑ x ∈ S, m x := by
  have cn := h.cut_nonneg S
  by_contra! fail
  have cheap : crossing (aggregate a) S + ∑ x ∈ S, m x < 1 := by
    have nonneg : 0 ≤ ∑ e ∈ G.boundary S, w e := sum_nonneg fun e _ => wn e
    linarith only [fail,nonneg]
  have no : bill G w m S < 1 := by unfold bill; linarith only [cn,fail]
  by_cases all : Whole B S
  · by_cases inside : ∃ i, B i ⊆ S
    · exact no.not_ge (whole S odd all inside)
    have sub : S ⊆ M := fun x hx => (h.regular x).mpr fun i hi =>
      inside ⟨i,all i ⟨x,mem_inter.mpr ⟨hi,hx⟩⟩⟩
    exact no.not_ge (regular S sub (card_pos.mp (Odd.pos odd)))
  unfold Whole at all
  push Not at all
  obtain ⟨i,hit,out⟩ := all
  obtain ⟨x,hx,xs,sub,cost⟩ := h.isolated cheap i hit out
  have eq := degree x
  rw [h.rep i hx] at eq
  rcases (S.erase x).eq_empty_or_nonempty with nil | live
  · have one : S = {x} := by simpa [nil] using (insert_erase xs).symm
    have boundary : G.boundary S = G.star univ x := by
      rw [one,← G.edmonds_cross]
      exact G.edmonds_unit x
    rw [boundary,one,sum_singleton] at fail
    rw [one] at cost
    linarith only [fail,eq,cost]
  have old := regular _ sub live
  unfold bill at old
  have big := h.large i x hx
  have low := h.nn x
  have smaller := h.misses (erase_subset x S)
  have change := deletion G w wn S x
  linarith only [old,eq,big,low,smaller,change,h.small,cost,fail]

end
end MultiTotal.Distribution

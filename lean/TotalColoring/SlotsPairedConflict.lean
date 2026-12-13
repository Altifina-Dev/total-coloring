import TotalColoring.SlotsPairedGreedy

/-!
# Many compatible pairs

If every remaining pair had too many selected neighbors then a count of
joins between selected and remaining pairs would force the selection to
be large already. Thus greedy coloring can continue to the required size.
-/

namespace TotalColoring.Paired

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

def joined (p q : V × V) : Prop := H.Adj p.1 q.2 ∨ H.Adj q.1 p.2

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
theorem joined_symm (p q : V × V) (h : joined H p q) : joined H q p := h.symm

theorem joined_count {A B : Finset V} {M : Finset (V × V)} (ok : Matching H A B M)
    {d : ℕ} (maxdeg : ∀ x, H.degree x ≤ d) (p : V × V) :
    (M.filter (joined H p)).card ≤ 2 * d := by
  let L := M.filter fun q => H.Adj p.1 q.2
  let R := M.filter fun q => H.Adj q.1 p.2
  have sub : M.filter (joined H p) ⊆ L ∪ R := by
    intro q hq
    obtain ⟨mem, h | h⟩ := mem_filter.mp hq
    · exact mem_union_left _ (mem_filter.mpr ⟨mem, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem, h⟩)
  have one : L.card ≤ d := by
    have rel : L.image Prod.snd ⊆ H.neighborFinset p.1 := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
      exact (H.mem_neighborFinset _ _).mpr (mem_filter.mp hq).2
    have le := card_le_card rel
    rw [H.card_neighborFinset_eq_degree, card_image_iff.mpr (ok.second.mono
      (show (L : Set (V × V)) ⊆ ↑M from filter_subset _ _))] at le
    exact le.trans (maxdeg _)
  have two : R.card ≤ d := by
    have rel : R.image Prod.fst ⊆ H.neighborFinset p.2 := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
      exact (H.mem_neighborFinset _ _).mpr (mem_filter.mp hq).2.symm
    have le := card_le_card rel
    rw [H.card_neighborFinset_eq_degree, card_image_iff.mpr (ok.first.mono
      (show (R : Set (V × V)) ⊆ ↑M from filter_subset _ _))] at le
    exact le.trans (maxdeg _)
  rw [two_mul]
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add one two)

theorem next_pair {A B : Finset V} {M : Finset (V × V)} (ok : Matching H A B M)
    {d k : ℕ} (pos : 0 < d) (maxdeg : ∀ x, H.degree x ≤ d)
    (low : d ≤ max A.card B.card) (many : 9 * max A.card B.card ≤ 10 * M.card)
    (need : 100 * k ≤ 55 * d + max A.card B.card)
    (S : Finset (V × V)) (sub : S ⊆ M) (small : S.card < k) :
    ∃ p ∈ M \ S, ((S.filter (joined H p)).card : ℝ) ≤ 7 / 10 * d := by
  have diff := card_sdiff_add_card_eq_card sub
  have ne : 0 < (M \ S).card := by omega
  by_contra! fail
  have bounds (p) (hp : p ∈ M \ S) : 7 * d ≤ 10 * (S.filter (joined H p)).card := by
    have : 7 * (d : ℝ) ≤ 10 * ((S.filter (joined H p)).card : ℝ) := by
      linarith only [fail p hp]
    exact_mod_cast this
  obtain ⟨p, hp⟩ := card_pos.mp ne
  have seen := (bounds p hp).trans (Nat.mul_le_mul_left 10 (card_filter_le _ _))
  have count : (M \ S).card * (7 * d) ≤ 10 * (S.card * (2 * d)) := by
    calc
      _ = ∑ _p ∈ M \ S, 7 * d := by simp
      _ ≤ ∑ p ∈ M \ S, 10 * (S.filter (joined H p)).card := sum_le_sum bounds
      _ = 10 * ∑ q ∈ S, ((M \ S).filter (joined H q)).card := by
        rw [← mul_sum]
        simp only [card_filter]
        rw [sum_comm]
        congr 1
        refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
        by_cases h : joined H p q
        · rw [ite_eq_left h, ite_eq_left (joined_symm H p q h)]
        · rw [ite_eq_right h, ite_eq_right (mt (joined_symm H q p) h)]
      _ ≤ _ := Nat.mul_le_mul_left _ (by
        simpa using sum_le_sum (s := S) (fun q _ =>
          joined_count H (ok.restrict (show M \ S ⊆ M from sdiff_subset)) maxdeg q))
  have frac : 7 * (M \ S).card ≤ 20 * S.card := by
    apply Nat.le_of_mul_le_mul_right _ pos
    linarith only [count]
  omega

end TotalColoring.Paired

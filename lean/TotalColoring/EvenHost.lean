import TotalColoring.EvenHostHall
import TotalColoring.EvenHostMatching
import TotalColoring.EvenHostDouble
import TotalColoring.EvenHostPowers

/-!
# The odd-degree reduction in Section 5

The inputs are a matching, its missed set, and a sample W tested on
all original neighborhoods and replacement graphs. Hall's theorem
chooses the second matching. Deleting the two matchings and adding the
edges between copies produces even degree d − 1. The sample controls the
artificial incidences in every tested set on either copy.
-/

namespace TotalColoring.EvenHost

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] {G M : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel M.Adj] {d : ℕ} {L : ℝ} {X W : Finset V} {T : Finset (Finset V)}
    {f : ↥X ↪ V}

abbrev Representatives.doubled (h : Representatives G X W f) (M : SimpleGraph V) :=
  double (h.residual M) (targets f)

structure Reduced (M : SimpleGraph V) [DecidableRel M.Adj] (d : ℕ) (L : ℝ)
    (T : Finset (Finset V)) (h : Representatives G X W f) : Prop where
  edges : h.second ≤ G
  separate : Disjoint M h.second
  matching : ∀ x, h.second.degree x = if x ∈ X ∪ targets f then 1 else 0
  remaining : ∀ x, (h.residual M).degree x + (if x ∈ targets f then 2 else 1) = d
  parity : Even (d - 1)
  regular : (h.doubled M).IsRegularOfDegree (d - 1)
  one : ∀ b x, artificial (h.doubled M) b x ≤ 1
  tested : ∀ b, ∀ Y ∈ T, (∑ x ∈ Y, (artificial (h.doubled M) b x : ℝ)) ≤
    2003 * L * scale d

theorem reduce_odd (odd : Odd d) (large : 37 ^ 8 ≤ d) (hl : 1 ≤ L)
    (reg : G.IsRegularOfDegree d) (sub : M ≤ G)
    (first : ∀ x, M.degree x = if x ∈ X then 0 else 1)
    (miss : ∀ y, ((X ∩ G.neighborFinset y).card : ℝ) ≤ 18 * error d)
    (tested : ∀ y, G.neighborFinset y ∈ T)
    (size : ∀ Y ∈ T, (Y.card : ℝ) ≤ 2002 * L * d)
    (sample : ∀ Y ∈ T, |((W ∩ Y).card : ℝ) - Y.card * rate d| ≤ error d) :
    ∃ (f : ↥X ↪ V) (h : Representatives G X W f), Reduced M d L T h := by
  have pos : 0 < d := lt_of_lt_of_le (by decide) large
  have ep : 0 < error d := by unfold error; positivity
  have room (y : V) : |((W ∩ G.neighborFinset y).card : ℝ) - scale d| ≤ error d := by
    have test := sample _ (tested y)
    rw [card_neighborFinset_eq_degree, reg, mean_eq pos] at test
    exact test
  obtain ⟨f, ok⟩ := partners_of_counts G ep (separated pos large) miss room
  let h : Representatives G X W f := ⟨fun i => (ok i).1, fun i => (ok i).2⟩
  have degrees := h.residual_degree reg sub first
  refine ⟨f, h, h.subgraph, h.disjoint first, h.second_degree, degrees, ?_,
    regular _ _ degrees, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := odd
    exact ⟨k, by omega⟩
  · intro b x
    rw [Representatives.doubled, artificial_eq]
    split <;> decide
  · intro b Y hy
    rw [← Nat.cast_sum, Representatives.doubled, artificial_sum]
    have incl : targets f ∩ Y ⊆ W ∩ Y := by
      intro x hx
      obtain ⟨used, mem⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨(mem_sdiff.mp (h.subset used)).1, mem⟩
    exact le_trans (by exact_mod_cast card_le_card incl) (sample_cap pos large hl
      (size Y hy) (sample Y hy))

end

end TotalColoring.EvenHost

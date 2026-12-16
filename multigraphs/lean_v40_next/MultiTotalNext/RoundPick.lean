import MultiTotalNext.RoundSample

/-! Transfer the two simultaneous discrepancy estimates from the rounded
simple supports to the union of the named matchings. -/

namespace MultiTotal.Round

open Finset TotalColoring TotalColoring.Round
open scoped Classical
noncomputable section

variable {V C E : Type} [Fintype C] (G : Graph V E)

def missed (M : C → Finset E) (x : V) : ℕ :=
  (univ.filter fun c => G.star (M c) x = ∅).card

theorem missed_sum (M : C → Finset E) (S : Finset V) :
    (∑ x ∈ S, (missed G M x : ℝ)) = ∑ c, losses (G.view (M c)) S := by
  calc
    _ = ∑ x ∈ S, ∑ c, if G.star (M c) x = ∅ then (1 : ℝ) else 0 := by
      simp only [missed, sum_boole]
    _ = _ := by
      rw [sum_comm]
      simp only [losses, G.view_free, sum_boole]

variable [Fintype E] [DecidableEq E]

theorem internal_sum {M : C → Finset E} (disj : Pairwise fun i j => Disjoint (M i) (M j))
    (thin : ∀ c, G.Matching (M c)) (S : Finset V) :
    ((G.inside S ∩ univ.biUnion M).card : ℝ) = ∑ c, Split.edges (G.view (M c)) S := by
  have pair : (↑(univ : Finset C) : Set C).PairwiseDisjoint (fun c => G.inside S ∩ M c) :=
    fun _ _ _ _ ne => (disj ne).mono inter_subset_right inter_subset_right
  rw [inter_biUnion, card_biUnion pair, Nat.cast_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [G.view_edges (thin c)]
  congr!

/-- Each marginal outside the corresponding spanning subgraph is zero.
Thus the sum across colors counts exactly the probability of the edge in
its unique supporting color, or zero when no color contains the edge. -/
theorem Law.outside {F : Finset E} {w : E → ℝ} {b : ℝ} {G : Graph V E}
    (law : Law G F w b) {e : E} (off : e ∉ F) : w e = 0 := by
  obtain ⟨p, ⟨nn, _, eq⟩, good, _⟩ := law.dist
  rw [← eq e]
  apply sum_eq_zero
  intro M _
  split
  next mem =>
    exact le_antisymm (le_of_not_gt fun pos => off ((good M pos).1 mem)) (nn M)
  next => rfl

variable [Fintype V] [DecidableEq V] [DecidableEq C]

theorem pick {F : C → Finset E} {T : Finset (Finset V)} {w : C → E → ℝ}
    {d p : ℕ} {L b : ℝ} (r : Ready d p L) (card : Fintype.card C ≤ d)
    (mu : G.mu ≤ 2) (disj : Pairwise fun i j => Disjoint (F i) (F j))
    (laws : ∀ c, Law G (F c) (w c) b)
    (small : ∀ S ∈ T, 3 * S.card ≤ d ^ 2)
    (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p)
    (singles : ∀ x, {x} ∈ T)
    (bound : ∀ S ∈ T, goalMiss C b S ≤ 1001 * d) :
    ∃ M : C → Finset E, (∀ c, M c ⊆ F c ∧ G.Matching (M c)) ∧
      (∀ S ∈ T, |(∑ x ∈ S, (missed G M x : ℝ)) - goalMiss C b S| ≤ 17 * Split.err d) ∧
      ∀ S : Finset V, (S.card : ℝ) ≤ L * d →
        |((G.inside S ∩ univ.biUnion M).card : ℝ) - ∑ e ∈ G.inside S, ∑ c, w c e| ≤
          7 * Real.sqrt L * eighth d * S.card := by
  obtain ⟨_, _, h⟩ := start_lists laws T d L
  have zero : expected G w ∅ = 0 := by simp [expected, Graph.inside]
  obtain ⟨J, good, miss, vol⟩ := h.finish zero r card
    (G.view_overlap disj mu) small few singles bound
  choose M sub thin eq using fun c => G.lift_view (good c).1 (good c).2
  have pair : Pairwise fun i j => Disjoint (M i) (M j) :=
    fun i j ne => (disj ne).mono (sub i) (sub j)
  refine ⟨M, fun c => ⟨sub c, thin c⟩, ?_, ?_⟩
  · intro S hs
    rw [missed_sum]
    simp_rw [eq]
    exact miss S hs
  · intro S hs
    rw [internal_sum G pair thin, sum_comm]
    simp_rw [eq]
    exact vol S hs

end
end MultiTotal.Round

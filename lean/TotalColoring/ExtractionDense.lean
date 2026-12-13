import TotalColoring.ExtractionRetained

/-!
# Dense graphs of bounded order relative to the degree

This is the double-cover lemma in Section 4. We record a core once as a
vertex set, even when either of two cells can represent it. Its retained
graph is on that set. An ordinary core has equal parts, so the walk bound
includes equal ends. A bipartite core has disjoint parts.

All cores lie in the same induced subgraph of the input. The inclusion of
the surviving vertex subtype gives their original vertices. Coverage is
measured against the order of the input, before either deletion.
-/

namespace TotalColoring.Extraction

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {L r : ℝ} {d t K : ℕ} {σ : ℕ → ℝ}

/-- The bounds on all projected cores, where `n` is the input order. -/
structure CoreBounds (C : CleanCover G d L r σ t) (n : ℕ) : Prop where
  disjoint : (C.cores : Set (Finset V)).PairwiseDisjoint id
  covered : (n : ℝ) ≤ ((∑ U ∈ C.cores, U.card : ℕ) : ℝ) + errorAt L r σ t * d
  represented : ∀ U ∈ C.cores, ∃ X ∈ C.P, C.core X = U
  shape : ∀ X ∈ C.P, (C.p X = X ∧ C.core X = C.part X) ∨
    (C.p X ≠ X ∧ Disjoint (C.part X) (C.part (C.p X)))
  degree : ∀ X ∈ C.P, ∀ u : C.core X,
    (1 - errorAt L r σ t) * d ≤ (C.retainedGraph X).degree u
  size : ∀ X ∈ C.P, (1 - errorAt L r σ t) * d ≤ (C.part X).card
  imbalance : ∀ X ∈ C.P,
    |((C.part X).card : ℝ) - (C.part (C.p X)).card| ≤ L * errorAt L r σ t * d
  walks : ∀ ℓ : ℕ, Odd ℓ → 16 * L / σ t + 3 ≤ ℓ → ∀ X ∈ C.P, ∀ u v : C.core X,
    u.val ∈ C.part X → v.val ∈ C.part (C.p X) →
      (σ t / (200 * L ^ 2)) ^ (ℓ - 1) * (C.size X : ℝ) ^ (ℓ - 1) ≤
        (((C.retainedGraph X).finsetWalkLength ℓ u v).card : ℝ)

theorem CleanCover.bounds (C : CleanCover G d L r σ t) (n : ℕ)
    (hd : 0 < d) (hr : 0 < r) (ht : 1 ≤ t) (hk : t ≤ K) (h : Hierarchy L σ K)
    (cap : ∀ x, G.degree x ≤ d) (order : (Fintype.card V : ℝ) ≤ L * d)
    (small : errorAt L r σ t ≤ 1 / 10)
    (covered : (n : ℝ) ≤ ((∑ U ∈ C.cores, U.card : ℕ) : ℝ) + errorAt L r σ t * d) :
    CoreBounds C n := by
  have lp : 0 < L := by linarith only [h.scale]
  have pos : 0 ≤ errorAt L r σ t := by unfold errorAt lossAt; positivity
  exact ⟨C.cores_disjoint, covered, fun _ hu => mem_image.mp hu,
    fun _ hx => C.core_form hx, fun _ hx => C.retained_degree hx,
    fun _ hx => C.part_size hd small hx, fun _ hx => C.imbalance hd cap order pos hx,
    fun _ odd long _ hx => C.walks hd h.scale (h.positive t ht hk) (h.cap t ht hk)
      small order cap hx odd long⟩

/-- Lemma `fd:double` with `r = √ρ`. Every odd length above the given
threshold works simultaneously in all the retained graphs. -/
theorem dense_cores (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (hd : 0 < d) (hr : 0 < r) (small : L * r ≤ 1 / 40) (cap : ∀ x, G.degree x ≤ d)
    (order : (Fintype.card V : ℝ) ≤ L * d)
    (dense : (1 - r ^ 2) * d * Fintype.card V ≤ 2 * (G.edgeFinset.card : ℝ))
    (h : Hierarchy L σ K) :
    ∃ S : Finset V, Trimmed G d L r S ∧ ∃ i, 1 ≤ i ∧ i ≤ K ∧
      errorAt L r σ i ≤ 1 / 10 ∧
      ∃ C : CleanCover (G.induce (S : Set V)) d L r σ i, CoreBounds C (Fintype.card V) := by
  obtain ⟨S, trim, i, hi, hk, bound, ⟨C⟩⟩ :=
    dense_clean_partition G hd hr small cap order dense h
  have size : (Fintype.card (S : Set V) : ℝ) ≤ L * d := by
    have cc : Fintype.card (S : Set V) = S.card := by simp
    rw [cc]
    exact le_trans (by exact_mod_cast card_le_univ _) order
  exact ⟨S, trim, i, hi, hk, bound, C,
    C.bounds _ hd hr hi hk h trim.upper size bound (projection_coverage trim C h.scale hr)⟩

end

end TotalColoring.Extraction

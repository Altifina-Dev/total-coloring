import TotalColoring.ExtractionTypes

/-!
# Choosing the tight parts in the original vertex set

A large core contributes no parts to the tests for additions. A tight
ordinary core contributes itself and a tight bipartite core contributes
both parts. For each tested part the opposite part retains the required
number of neighbors at every vertex.
-/

namespace TotalColoring.Extraction

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} {G : SimpleGraph V} {d i J K : ℕ} {σ α : ℕ → ℝ} {L ε r : ℝ}

/-- The chosen parts and the type come from a single representation. -/
def Assigned (G : SimpleGraph V) (W : Finset V) (d : ℕ) (L r ε : ℝ)
    (σ α : ℕ → ℝ) (J : ℕ) (parts : Finset (Finset V)) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (H : SimpleGraph Z) (_ : DecidableRel H.Adj)
    (f : Z ↪ V) (n i : ℕ) (C : CleanCover H d L r σ i) (X : Finset (Z ⊕ Z)),
    (∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)) ∧ X ∈ C.P ∧ W = (C.core X).map f ∧
    CoreBounds C n ∧ Classified C X ε α J ∧ errorAt L r σ i < ε ∧
    ((Tight C X ε ∧ parts = {(C.part X).map f, (C.part (C.p X)).map f}) ∨
      (¬ Tight C X ε ∧ parts = ∅))

theorem StageCore.choose_parts {W : Finset V} (stage : StageCore G d L r σ K W)
    (hl : 1 ≤ L) (εpos : 0 < ε)
    (cal : ∀ i, 1 ≤ i → i ≤ K → Calibrated L ε α σ r i J) :
    ∃ parts, Assigned G W d L r ε σ α J parts := by
  obtain ⟨Z, _, H, _, f, n, k, C, X, induced, _, _, hk, top, bounds, hx, eq⟩ := stage
  have ty := classify C X bounds hx hl εpos (cal k hk top)
  have small := (cal k hk top).error_lt hl εpos
  by_cases tight : Tight C X ε
  · exact ⟨_, Z, inferInstance, H, inferInstance, f, n, k, C, X, induced, hx, eq,
      bounds, ty, small, Or.inl ⟨tight, rfl⟩⟩
  · exact ⟨∅, Z, inferInstance, H, inferInstance, f, n, k, C, X, induced, hx, eq,
      bounds, ty, small, Or.inr ⟨tight, rfl⟩⟩

variable [DecidableRel G.Adj]

theorem degreeTo_map {Z : Type} {H : SimpleGraph Z} [DecidableRel H.Adj]
    (f : Z ↪ V) (induced : ∀ x y, H.Adj x y ↔ G.Adj (f x) (f y))
    (S : Finset Z) (x : Z) : degreeTo G (S.map f) (f x) = degreeTo H S x := by
  unfold degreeTo
  rw [filter_map, card_map]
  have eq : S.filter (G.Adj (f x) ∘ f) = S.filter (H.Adj x) := by
    ext y
    simp only [mem_filter, Function.comp_apply, induced]
  rw [eq]

/-- At each tight part the opposite part is available for counting
boundary edges. The opposite part is itself for an ordinary core. -/
structure OriginalParts (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (ε : ℝ)
    (W : Finset V) (parts : Finset (Finset V)) : Prop where
  inside : ∀ S ∈ parts, S ⊆ W
  disjoint : (parts : Set (Finset V)).PairwiseDisjoint id
  size : ∀ S ∈ parts, (1 - ε) * d ≤ S.card ∧ S.card ≤ (1 + ε) * d
  retained : ∀ S ∈ parts, ∃ T ∈ parts, S ∪ T = W ∧
    ∀ x ∈ S, (1 - ε) * d ≤ degreeTo G T x

private theorem pair_original {W A B : Finset V}
    (whole : A ∪ B = W) (shape : A = B ∨ Disjoint A B)
    (one : (1 - ε) * d ≤ A.card ∧ A.card ≤ (1 + ε) * d)
    (two : (1 - ε) * d ≤ B.card ∧ B.card ≤ (1 + ε) * d)
    (left : ∀ x ∈ A, (1 - ε) * d ≤ degreeTo G B x)
    (right : ∀ x ∈ B, (1 - ε) * d ≤ degreeTo G A x) :
    OriginalParts G d ε W {A, B} := by
  constructor
  · intro S hs
    rw [← whole]
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
  · rw [coe_insert, coe_singleton, Set.pairwiseDisjoint_insert]
    refine ⟨Set.pairwiseDisjoint_singleton _ _, ?_⟩
    intro T ht ne
    obtain rfl := Set.mem_singleton_iff.mp ht
    exact shape.resolve_left ne
  · intro S hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact one
    · exact two
  · intro S hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ⟨B, by simp, whole, left⟩
    · exact ⟨A, by simp, (union_comm _ _).trans whole, right⟩

theorem Assigned.original {W : Finset V} {parts : Finset (Finset V)}
    (assigned : Assigned G W d L r ε σ α J parts) : OriginalParts G d ε W parts := by
  obtain ⟨Z, _, H, _, f, n, k, C, X, induced, hx, eq, bounds, _, small, sel⟩ := assigned
  rcases sel with ⟨tight, rfl⟩ | ⟨_, rfl⟩
  · have degree (Y : Finset (Z ⊕ Z)) (hy : Y ∈ C.P) :
        ∀ x ∈ (C.part Y).map f, (1 - ε) * d ≤ degreeTo G ((C.part (C.p Y)).map f) x := by
      intro x xin
      obtain ⟨u, hu, rfl⟩ := mem_map.mp xin
      rw [degreeTo_map f induced]
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left small.le 1)
        (show 0 ≤ (d : ℝ) by positivity)).trans (C.retained hy hu)
    apply pair_original
    · rw [eq, CleanCover.core, map_union]
    · rcases bounds.shape X hx with ⟨same, _⟩ | ⟨_, sep⟩
      · exact Or.inl (by rw [same])
      · exact Or.inr ((disjoint_map f).mpr sep)
    · rw [card_map]
      exact tight.1
    · rw [card_map]
      exact tight.2
    · exact degree X hx
    · have rev := degree (C.p X) (C.partners.mem X hx)
      rw [C.partners.involutive X hx] at rev
      exact rev
  · exact ⟨by simp, by simp, by simp, by simp⟩

theorem TwoScales.choose_parts [Fintype V] {A P : Finset (Finset V)} {μ w : ℝ}
    (scales : TwoScales G d μ w L r σ K A P) (hl : 1 ≤ L) (εpos : 0 < ε)
    (cal : ∀ i, 1 ≤ i → i ≤ K → Calibrated L ε α σ r i J) :
    ∃ parts : Finset V → Finset (Finset V), ∀ W ∈ P,
      Assigned G W d L r ε σ α J (parts W) ∧ OriginalParts G d ε W (parts W) := by
  have choose (W : Finset V) (hw : W ∈ P) :=
    (scales.second.1.valid W hw).choose_parts hl εpos cal
  let parts := fun W => if hw : W ∈ P then (choose W hw).choose else ∅
  refine ⟨parts, fun W hw => ?_⟩
  have assigned : Assigned G W d L r ε σ α J (parts W) := by
    simpa [parts, hw] using (choose W hw).choose_spec
  exact ⟨assigned, assigned.original⟩

end

end TotalColoring.Extraction

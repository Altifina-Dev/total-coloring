import TotalColoring.ExtractionThresholds

/-!
# Tight and large cores at the second scale

The two parts of a projected core differ in order by at most half the
precision times the degree. If one part exceeds the upper threshold for
a tight part, both parts therefore meet the lower bound for the chosen
large type. The degree and walk bounds use the same type and odd length.
-/

namespace TotalColoring.Extraction

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} {L ε r : ℝ} {d i J K : ℕ} {σ α : ℕ → ℝ}

theorem Calibrated.error_lt (c : Calibrated L ε α σ r i J)
    (hl : 1 ≤ L) (εpos : 0 < ε) : errorAt L r σ i < ε := by
  by_contra! h
  have pos := εpos.le.trans h
  linarith only [c.accuracy, h, εpos, mul_le_mul_of_nonneg_right hl pos]

section

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (C : CleanCover G d L r σ i) (X : Finset (V ⊕ V))

/-- The order bounds for a tight part in the second family. -/
def TightOrder (ε : ℝ) : Prop :=
  (1 - ε) * d ≤ (C.part X).card ∧ (C.part X).card ≤ (1 + ε) * d

def Tight (ε : ℝ) : Prop := TightOrder C X ε ∧ TightOrder C (C.p X) ε

/-- All estimates refer to the same retained graph and the same two parts. -/
structure Large (α : ℕ → ℝ) (j ℓ : ℕ) : Prop where
  odd : Odd ℓ
  minimum : 3 ≤ ℓ
  maximum : ℓ ≤ j
  first : (1 + 1 / (j : ℝ)) * d ≤ (C.part X).card
  second : (1 + 1 / (j : ℝ)) * d ≤ (C.part (C.p X)).card
  degree : ∀ u : C.core X, (1 - α j) * d ≤ (C.retainedGraph X).degree u
  walks : ∀ u v : C.core X, u.val ∈ C.part X → v.val ∈ C.part (C.p X) →
    1 / (j : ℝ) * (C.size X : ℝ) ^ (ℓ - 1) ≤
      (((C.retainedGraph X).finsetWalkLength ℓ u v).card : ℝ)

/-- Tight takes priority if both classifications would be available. -/
structure Classified (ε : ℝ) (α : ℕ → ℝ) (J : ℕ) : Prop where
  minimum : ∀ u : C.core X, (1 - ε) * d ≤ (C.retainedGraph X).degree u
  kind : Tight C X ε ∨ (¬ Tight C X ε ∧ ∃ j ℓ, 3 ≤ j ∧ j ≤ J ∧ Large C X α j ℓ)

theorem classify {n : ℕ} (bounds : CoreBounds C n) (hx : X ∈ C.P)
    (hl : 1 ≤ L) (εpos : 0 < ε) (cal : Calibrated L ε α σ r i J) :
    Classified C X ε α J := by
  have hd : 0 ≤ (d : ℝ) := by positivity
  have cmp := mul_le_mul_of_nonneg_right (sub_le_sub_left (cal.error_lt hl εpos).le 1) hd
  refine ⟨fun u => cmp.trans (bounds.degree X hx u), ?_⟩
  by_cases tight : Tight C X ε
  · exact Or.inl tight
  obtain ⟨ℓ, j, top, ty, deg⟩ := cal.choice
  have first := cmp.trans (bounds.size X hx)
  have second := cmp.trans (bounds.size (C.p X) (C.partners.mem X hx))
  have exceeds : (1 + ε) * d < (C.part X).card ∨ (1 + ε) * d < (C.part (C.p X)).card := by
    by_contra! h
    exact tight ⟨⟨first, h.1⟩, ⟨second, h.2⟩⟩
  obtain ⟨low, high⟩ := abs_le.mp (bounds.imbalance X hx)
  have err := mul_le_mul_of_nonneg_right cal.accuracy hd
  have gap := mul_le_mul_of_nonneg_right ty.margin hd
  refine Or.inr ⟨tight, j, ℓ, ty.minimum.trans ty.type, top, ty.odd, ty.minimum, ty.type,
    ?_, ?_, ?_, ?_⟩
  · rcases exceeds with h | h <;> linarith only [h, low, high, err, gap,
      mul_nonneg εpos.le hd]
  · rcases exceeds with h | h <;> linarith only [h, low, high, err, gap,
      mul_nonneg εpos.le hd]
  · intro u
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left deg 1) hd).trans (bounds.degree X hx u)
  · intro u v hu hv
    exact (mul_le_mul_of_nonneg_right ty.coefficient (by positivity)).trans
      (bounds.walks ℓ ty.odd ty.length X hx u v hu hv)

end

/-- Every second-family member supplied by the packing proof comes with
a classification and an induced embedding back into the original graph. -/
theorem StageCore.classified {G : SimpleGraph V} {W : Finset V}
    (stage : StageCore G d L r σ K W) (hl : 1 ≤ L) (εpos : 0 < ε)
    (cal : ∀ i, 1 ≤ i → i ≤ K → Calibrated L ε α σ r i J) :
    (W.card : ℝ) ≤ L * d ∧
    ∃ (Z : Type) (_ : Fintype Z) (H : SimpleGraph Z) (_ : DecidableRel H.Adj)
      (f : Z ↪ V) (n i : ℕ) (C : CleanCover H d L r σ i) (X : Finset (Z ⊕ Z)),
      (∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)) ∧ X ∈ C.P ∧ W = (C.core X).map f ∧
      CoreBounds C n ∧ Classified C X ε α J := by
  obtain ⟨Z, _, H, _, f, n, k, C, X, induced, size, order, hk, upper, bounds, hx, rfl⟩ := stage
  refine ⟨?_, Z, inferInstance, H, inferInstance, f, n, k, C, X, induced, hx, rfl, bounds,
    classify C X bounds hx hl εpos (cal k hk upper)⟩
  rw [card_map]
  exact le_trans (by exact_mod_cast (card_le_univ (C.core X)).trans size) order

end

end TotalColoring.Extraction

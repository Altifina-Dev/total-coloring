import MultiTotalNext.FirstBounds

/-! The constraint graph for all tight and small parts together.
All estimates here are independent of the multiplicity bound. -/

namespace MultiTotal.Absorption

open Finset TotalColoring.Extraction TotalColoring.LargeCore
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype I] [Fintype E] {G : Graph V E}
    [DecidableRel G.underlying.Adj] {d : ℕ} {r b α θ : ℝ} {A : Finset (Finset V)}
    (P : Absorption V I)

def targets (G : Graph V E) [DecidableRel G.underlying.Adj] (d : ℕ)
    (A : Finset (Finset V)) : Finset (Finset V) :=
  A ∪ (univ.filter P.tested).image (P.enlarged G d)

theorem mem_targets {S : Finset V} :
    S ∈ P.targets G d A ↔ S ∈ A ∨ ∃ i, P.tested i ∧ P.enlarged G d i = S := by
  simp [targets]

variable [Fintype V]

/-- The extra parts needed for Lemma 6.3 have small total contact because
their retained edge sets have small deficits after absorption. -/
theorem contacts (hG : G.delta ≤ d) (hd : 0 < d) (family : FirstFamily G.underlying d r α A)
    (outside : ∀ S ∈ A, Disjoint P.available S)
    (old : ∀ S ∈ A, ∀ i, Disjoint (P.part i) S)
    (low : P.Budget G d b) (rate : 3 * b ≤ 100 * r) :
    First.Contacts G.underlying d r (P.exterior G d) (P.targets G d A) := by
  have far (S : Finset V) (hs : S ∈ A) : Disjoint (P.exterior G d) S :=
    (outside S hs).mono_left (fun x hx => (P.partition G d x).mpr (.inl hx))
  have sep (S : Finset V) (hs : S ∈ A) (i : I) : Disjoint (P.enlarged G d i) S :=
    disjoint_union_left.mpr ⟨old S hs i, (outside S hs).mono_left (P.added_sub G d i)⟩
  apply G.first_contacts hG family far
  · intro S hs T ht ne
    change S ∈ P.targets G d A at hs
    change T ∈ P.targets G d A at ht
    rw [P.mem_targets] at hs ht
    rcases hs with hs | ⟨i, _, rfl⟩ <;> rcases ht with ht | ⟨j, _, rfl⟩
    · exact family.disjoint hs ht ne
    · exact (sep S hs j).symm
    · exact sep T ht i
    · exact P.enlarged_disjoint hG hd i j fun eq => ne (congrArg (P.enlarged G d) eq)
  · intro S hs
    rcases (P.mem_targets.mp hs) with hs | ⟨i, _, rfl⟩
    · exact far S hs
    · exact P.exterior_away G d i
  · intro S hs h
    obtain ⟨i, _, rfl⟩ := (P.mem_targets.mp hs).resolve_left h
    exact ⟨P.retained G d i, P.retained_away d i, (P.boundary_budget hG hd low i).trans
      (mul_le_mul_of_nonneg_right rate (sq_nonneg _))⟩

/-- Lemma 6.3 after choosing and enlarging an arbitrary admissible packing
outside the first family. The graph is the same in Proposition 14.1. -/
theorem holes (hG : G.delta ≤ d) (hd : 0 < d) (family : FirstFamily G.underlying d r α A)
    (outside : ∀ S ∈ A, Disjoint P.available S)
    (old : ∀ S ∈ A, ∀ i, Disjoint (P.part i) S)
    (low : P.Budget G d b) (rate : 3 * b ≤ 100 * r)
    (ht : 0 < θ) (pos : 0 ≤ r) (tiny : 100 * r ≤ θ ^ 3 / 100)
    (beta : r ^ 2 ≤ θ) (small : r ^ 2 ≤ 1) (large : 4 ≤ r ^ 2 * d) (x : V) :
    let X := P.exterior G d
    let J := constraint G.underlying d θ X (P.targets G d A)
    J.degree x ≤ d ∧ ((1 - r ^ 2 / 100) * d ≤ (J.degree x : ℝ) →
      J.neighborFinset x = X.filter (G.underlying.Adj x) ∧
      r ^ 2 * d ^ 2 / 4 ≤ ((missingPairs J (J.neighborFinset x)).card : ℝ)) :=
  G.holes (P.contacts hG hd family outside old low rate) hd ht pos tiny beta small large x

theorem weights (h : First.Contacts G.underlying d r (P.exterior G d) (P.targets G d A))
    (hd : 0 < d) :
    (∀ x, ∑ S ∈ P.targets G d A, degreeTo G.underlying S x / d ≤ 1) ∧
    ∀ S ∈ P.targets G d A, ∑ x ∈ P.exterior G d, degreeTo G.underlying S x / d ≤
      100 * r * d := by
  have dp : (0 : ℝ) < d := by positivity
  constructor
  · intro x
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ dp, one_mul]
    exact h.row x
  · intro S hs
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ dp]
    exact (h.bound S hs).trans_eq (by ring)

end
end MultiTotal.Absorption

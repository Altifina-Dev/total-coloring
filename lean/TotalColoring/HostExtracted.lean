import TotalColoring.HostFamily

/-!
# The replacement host for the extracted cores

Use each first-family member unchanged. The two sides of every
second-family member come from the same classification witness, with
exactly the prescribed additions in the tight case. The gap comes
from the actual exterior after these additions.
-/

namespace TotalColoring.Host

open SimpleGraph Finset Extraction
open scoped Classical

noncomputable section

variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {d K J : ℕ} {μ L w r ε : ℝ} {α σ : ℕ → ℝ} {A P : Finset (Finset V)}
    {parts : Finset V → Finset (Finset V)}

def sides (A : Finset (Finset V)) (q : ↥P → Finset V × Finset V) :
    ↥A ⊕ ↥P → Finset V × Finset V
  | .inl S => (S.val, S.val)
  | .inr W => q W

def cores (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (μ : ℝ)
    (A P : Finset (Finset V)) (parts : Finset V → Finset (Finset V)) :
    ↥A ⊕ ↥P → Finset V
  | .inl S => S.val
  | .inr W => enlarged G d μ A P parts W.val

theorem away_iff (x : V) :
    (∀ i, x ∉ cores G d μ A P parts i) ↔ x ∈ exteriorSet G d μ A P parts := by
  constructor
  · intro out
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hx
    rcases mem_union.mp hx with first | second
    · obtain ⟨S, hs, mem⟩ := mem_covered.mp first
      exact out (.inl ⟨S, hs⟩) mem
    · obtain ⟨W, hw, mem⟩ := mem_biUnion.mp second
      exact out (.inr ⟨W, hw⟩) mem
  · intro hx i hi
    apply (mem_sdiff.mp hx).2
    rcases i with S | W
    · exact mem_union_left _ (mem_covered.mpr ⟨S.val, S.property, hi⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨W.val, W.property, hi⟩)

variable (h : Extracted G d μ w L r ε σ α K J A P parts)

include h

theorem joined (hl : 1 ≤ L) (scale : 160 * w ≤ μ) (cap : μ ≤ 1 / 10000)
    (q : ↥P → Finset V × Finset V)
    (good : ∀ W : P, FinalPair G d μ L r ε σ α J A P parts W.val (q W)) :
    PairFamily G d L (sides A q) (cores G d μ A P parts) := by
  have first (S : A) : SideBound G d L S.val S.val := by
    have core := h.pack.first.core S.val S.property
    have dn : 0 ≤ (d : ℝ) := by positivity
    constructor
    · have cmp : 1 + 100 * w ≤ L + 2 := by linarith only [hl, scale, cap]
      linarith only [(abs_le.mp core.size).2, mul_le_mul_of_nonneg_right cmp dn]
    · intro x hx
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left cap 1) dn).trans (core.inside x hx)
  have different (S : A) (W : P) :
      Disjoint (cores G d μ A P parts (.inl S)) (cores G d μ A P parts (.inr W)) :=
    (h.avoids W.val W.property).symm.mono_left
      (fun x hx => mem_covered.mpr ⟨S.val, S.property, hx⟩)
  constructor
  · rintro (S | W)
    · exact union_idempotent _
    · exact (good W).union
  · rintro (S | W) (T | Y) ne
    · exact h.pack.first.disjoint S.property T.property
        (fun eq => ne (congrArg Sum.inl (Subtype.ext eq)))
    · exact different S Y
    · exact (different T W).symm
    · exact h.disjoint W.property Y.property
        (fun eq => ne (congrArg Sum.inr (Subtype.ext eq)))
  · rintro (S | W)
    · exact Or.inl rfl
    · exact (good W).shape
  · rintro (S | W)
    · exact first S
    · exact (good W).left
  · rintro (S | W)
    · exact first S
    · exact (good W).right

/-- Step 4 with the final parts supplied by the extraction. In the host
the gap is the minimum of the second-scale gap and nine tenths. -/
theorem realize_extracted (ready : Ready L d) (reg : G.IsRegularOfDegree d)
    (scale : 160 * w ≤ μ) (small : 8 * ε ≤ μ) (cap : μ ≤ 1 / 10000) :
    ∃ q : ↥P → Finset V × Finset V,
      (∀ W : P, FinalPair G d μ L r ε σ α J A P parts W.val (q W)) ∧
      ∃ f : PairFamily G d L (sides A q) (cores G d μ A P parts),
        (∀ x, f.family.exterior x ↔ x ∈ exteriorSet G d μ A P parts) ∧
        ∃ R : f.family.Rows G L d, f.family.Realized G R (r ^ 2) := by
  have choose (W : P) := final_pair h ready reg small cap W.property
  obtain ⟨q, good⟩ := Classical.axiomOfChoice choose
  let f := joined h ready.scale scale cap q good
  have out (x : V) : f.family.exterior x ↔ x ∈ exteriorSet G d μ A P parts :=
    (f.exterior x).trans (away_iff x)
  refine ⟨q, good, f, out, f.family.realize G ready reg f.bounds ?_⟩
  intro T away size
  exact h.secondGap T (fun x hx => (out x).mp (away x hx)) size

end

end TotalColoring.Host

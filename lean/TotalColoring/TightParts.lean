import TotalColoring.Geometry
import TotalColoring.ExtractionParts

/-! Section 4. Quantitative bounds on the tight parts after enlargement.
The attracting part T sends its new vertices to the opposite part S.
When the core is ordinary the two original parts coincide. -/

namespace TotalColoring.Extraction

open Finset
open scoped Classical

noncomputable section

variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {d K J : ℕ} {μ L w r ε : ℝ} {α σ : ℕ → ℝ} {A P : Finset (Finset V)}
    {parts : Finset V → Finset (Finset V)}

def outsideBoth (A P : Finset (Finset V)) := univ \ (covered A ∪ covered P)

def bigger (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (μ : ℝ)
    (A P : Finset (Finset V)) (S T : Finset V) :=
  S ∪ additions G d μ (outsideBoth A P) T

/-- S is a final part and T its final opposite part. The contact cap
is required only on the final exterior X. -/
structure TightBounds (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (μ ε : ℝ) (X S T : Finset V) : Prop where
  size : |(S.card : ℝ) - d| ≤ 3 * ε * d
  degree : ∀ x ∈ S, (1 - μ) * d ≤ degreeTo G T x
  outside : ∀ x ∈ X, degreeTo G S x ≤ (1 - μ / 4) * d
  boundary : ∑ x ∈ S, ((d : ℝ) - degreeTo G T x) ≤ 2 * ε * d ^ 2

theorem avoids_original {W S : Finset V} (hw : W ∈ P) (hs : S ⊆ W) :
    Disjoint (outsideBoth A P) S := by
  apply disjoint_left.mpr
  intro x hx sx
  exact (mem_sdiff.mp hx).2 (mem_union_right _ (mem_covered.mpr ⟨W, hw, hs sx⟩))

theorem tight_bounds (reg : G.IsRegularOfDegree d) (hd : 0 < d)
    (pos : 0 < ε) (small : 8 * ε ≤ μ) (cap : μ ≤ 1 / 4)
    {W S : Finset V} (hw : W ∈ P) (original : OriginalParts G d ε W (parts W))
    (hs : S ∈ parts W) (A : Finset (Finset V)) :
    ∃ T ∈ parts W, S ∪ T = W ∧
      TightBounds G d μ ε (exteriorSet G d μ A P parts)
        (bigger G d μ A P S T) (bigger G d μ A P T S) := by
  obtain ⟨T, ht, eq, low⟩ := original.retained S hs
  obtain ⟨R, hr, _, opposite⟩ := original.retained T ht
  let Z := additions G d μ (outsideBoth A P) T
  have top : (Z.card : ℝ) ≤ 2 * ε * d :=
    additions_bound G reg hd cap (avoids_original hw (original.inside _ hr)) pos.le
      (by linarith) (original.size T ht).2 opposite
  have dis : Disjoint S Z := (avoids_original hw (original.inside S hs)).symm.mono_right
    (show Z ⊆ outsideBoth A P from filter_subset _ _)
  have dn : 0 ≤ (d : ℝ) := by positivity
  have scale := mul_le_mul_of_nonneg_right small dn
  have ep := mul_nonneg pos.le dn
  have old (x : V) (hx : x ∈ S) :
      (1 - ε) * d ≤ degreeTo G (bigger G d μ A P T S) x :=
    (low x hx).trans (degreeTo_mono G subset_union_left x)
  have new (x : V) (hx : x ∈ Z) :
      (1 - μ / 2) * d ≤ degreeTo G (bigger G d μ A P T S) x :=
    (mem_filter.mp hx).2.trans (degreeTo_mono G subset_union_left x)
  obtain ⟨left, right⟩ := original.size S hs
  refine ⟨T, ht, eq, ?_, ?_, ?_, ?_⟩
  · change |((S ∪ Z).card : ℝ) - d| ≤ _
    rw [card_union_of_disjoint dis, Nat.cast_add, abs_le]
    constructor <;> linarith only [left, right, top, ep, Nat.cast_nonneg (α := ℝ) Z.card]
  · intro x hx
    rcases mem_union.mp hx with before | later
    · linarith only [scale, ep, old x before]
    · linarith only [scale, ep, new x later]
  · intro x hx
    obtain ⟨_, avoid⟩ := mem_sdiff.mp hx
    have free : x ∈ outsideBoth A P := by
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hx'
      apply avoid
      rcases mem_union.mp hx' with ha | hp
      · exact mem_union_left _ ha
      obtain ⟨U, hu, xu⟩ := mem_covered.mp hp
      exact mem_union_right _ (mem_biUnion.mpr ⟨U, hu, mem_union_left _ xu⟩)
    have few : degreeTo G S x < (1 - μ / 2) * d := by
      apply lt_of_not_ge
      intro many
      exact avoid (mem_union_right _ (mem_biUnion.mpr ⟨W, hw,
        mem_union_right _ (mem_biUnion.mpr ⟨S, hs, mem_filter.mpr ⟨free, many⟩⟩)⟩))
    rw [bigger, degreeTo_union G dis]
    linarith only [few, degreeTo_le_card G Z x, top, scale]
  · let f (x : V) := (d : ℝ) - degreeTo G (bigger G d μ A P T S) x
    have fst : ∑ x ∈ S, f x ≤ S.card * (ε * d) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x hx => by unfold f; linarith only [old x hx]
    have snd : ∑ x ∈ Z, f x ≤ Z.card * (μ / 2 * d) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x hx => by unfold f; linarith only [new x hx]
    change ∑ x ∈ S ∪ Z, f x ≤ _
    rw [sum_union dis]
    linarith only [fst, snd, mul_le_mul_of_nonneg_right right ep,
      mul_le_mul_of_nonneg_right top (show 0 ≤ μ / 2 * d by linarith only [scale, ep]),
      mul_le_mul_of_nonneg_right cap (show 0 ≤ ε * d ^ 2 by positivity),
      mul_le_mul_of_nonneg_right (show ε ≤ 1 / 4 by linarith only [small, cap])
        (show 0 ≤ ε * d ^ 2 by positivity), show 0 ≤ ε * d ^ 2 by positivity]

end

end TotalColoring.Extraction

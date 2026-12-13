import TotalColoring.TightParts

/-! Simultaneous conclusion of the extraction estimates. All density
inequalities concern the host graph, including those for unions after
adding high-contact exterior vertices to tight parts. -/

namespace TotalColoring.Extraction

open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {d K J : ℕ} {a : CoreAllowances} {μ L w r ε : ℝ} {α σ : ℕ → ℝ}
    {A P : Finset (Finset V)}

structure Extracted (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (μ w L r ε : ℝ) (σ α : ℕ → ℝ) (K J : ℕ)
    (A P : Finset (Finset V)) (parts : Finset V → Finset (Finset V)) : Prop where
  pack : TwoScales G d μ w L r σ K A P
  classified : ∀ W ∈ P, Assigned G W d L r ε σ α J (parts W)
  original : ∀ W ∈ P, OriginalParts G d ε W (parts W)
  disjoint : (P : Set (Finset V)).PairwiseDisjoint (enlarged G d μ A P parts)
  avoids : ∀ W ∈ P, Disjoint (enlarged G d μ A P parts W) (covered A)
  tight : ∀ W ∈ P, ∀ S ∈ parts W, ∃ T ∈ parts W, S ∪ T = W ∧
    TightBounds G d μ ε (exteriorSet G d μ A P parts)
      (bigger G d μ A P S T) (bigger G d μ A P T S)
  firstGap : ∀ U ⊆ exteriorSet G d μ A P parts, U.card ≤ d →
    2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤ (1 - 50 * w ^ 2) * d * U.card
  secondGap : ∀ U ⊆ exteriorSet G d μ A P parts, (U.card : ℝ) ≤ L * d →
    2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤ (1 - r ^ 2) * d * U.card
  mixedGap : ∀ Q ⊆ P, ∀ X ⊆ exteriorSet G d μ A P parts,
    ε * d ≤ (X.card : ℝ) → ∀ U, U = X ∪ Q.biUnion (enlarged G d μ A P parts) →
    (U.card : ℝ) ≤ L * d →
    2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤ (1 - r ^ 2) * d * U.card

theorem extract (reg : G.IsRegularOfDegree d) (hd : 0 < d)
    (s : Scales L ε α σ K J r) (small : 8 * ε ≤ μ) (cap : μ ≤ 1 / 4)
    (pack : TwoScales G d μ w L r σ K A P) :
    ∃ parts, Extracted G d μ w L r ε σ α K J A P parts := by
  obtain ⟨parts, key⟩ := pack.choose_parts s.hierarchy.scale s.positive s.calibrated
  refine ⟨parts, pack, fun W hw => (key W hw).1, fun W hw => (key W hw).2,
    TwoScales.enlarged_disjoint G pack parts reg hd (by linarith only [cap])
      (fun W hw => (key W hw).2.inside), ?_, ?_, ?_, ?_, ?_⟩
  · intro W hw
    apply disjoint_left.mpr
    intro x hx ha
    rcases mem_union.mp hx with before | later
    · exact (mem_sdiff.mp (pack.second.1.inside W hw before)).2 ha
    obtain ⟨_, _, h⟩ := mem_biUnion.mp later
    exact (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_union_left _ ha)
  · intro W hw S hs
    exact tight_bounds reg hd s.positive small cap hw (key W hw).2 hs A
  · intro U sub size
    exact pack.small U size (TwoScales.outside G parts sub).1
  · intro U sub size
    exact TwoScales.exterior_after G pack parts sub size
  · intro Q select X out gain U eq size
    exact s.augmented_gap hd pack parts select out eq size gain

/-- Uniform parameter choices and the two families of extracted pieces.
The constants apply to every regular host, with no bound on its order. -/
theorem exists_extraction (hl : 1 ≤ L) (hw : 0 < w) (scale : 160 * w ≤ μ)
    (cap : μ ≤ 1 / 4) (εpos : 0 < ε) (small : 8 * ε ≤ μ)
    (positive : ∀ j, 3 ≤ j → 0 < α j) :
    ∃ (K J : ℕ) (σ : ℕ → ℝ) (r : ℝ), Scales L ε α σ K J r ∧
      ∀ (d : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        0 < d → G.IsRegularOfDegree d →
        ∃ A P parts, Extracted G d μ w L r ε σ α K J A P parts := by
  obtain ⟨K, J, σ, r, s⟩ := choose_scales hl εpos positive
  refine ⟨K, J, σ, r, s, ?_⟩
  intro d V _ G _ hd reg
  obtain ⟨A, P, pack⟩ := two_scale_extraction G reg hd hw scale cap s.start s.tiny s.hierarchy
  exact ⟨A, P, extract reg hd s small cap pack⟩

end TotalColoring.Extraction

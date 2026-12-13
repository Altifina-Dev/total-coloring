import TotalColoring.ReindexImages
import TotalColoring.ReindexParts
import TotalColoring.RetainImage

/-! Supply the exact family of retained subgraphs to the tight and
large vertex stages. The three local constructions share a single
painting and the same numbering on each retained subgraph. -/

namespace TotalColoring.Prepared

open Finset Extraction Host Tight
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d K J : ℕ} {a : CoreAllowances} {w L r ε : ℝ} {σ α : ℕ → ℝ}
    {A P : Finset (Finset V)} {parts : Finset V → Finset (Finset V)}
    (data : Prepared G d a.μ w L r ε σ α K J A P parts)
    (painted : data.f.family.Painted G d (exteriorSet G d a.μ A P parts)
      (tightFamily G d a.μ ε A P parts) (a.μ/4))

theorem assemble (scale : PlacementScale d (pairCap+6) a.μ (a.μ/4) w)
    (first : ∀ (S : ↥A) (R : Retained G S.val S.val),
      Nonempty (R.C.First painted.paint S.val w))
    (tight : ∀ W : ↥P, parts W.val ≠ ∅ → ∀ R : Retained G (data.q W).1 (data.q W).2,
      ∃ B : R.C.TightPair painted.paint a w pairCap, B.Contacts (a.μ/4))
    (large : ∀ W : ↥P, parts W.val = ∅ → ∀ R : Retained G (data.q W).1 (data.q W).2,
      Nonempty (R.C.Large painted.paint a L J)) :
    Nonempty (BeforeTight G d a w L J A) := by
  let R (i : ↥A ⊕ ↥P) := Retained.make G (sides A data.q i).1 (sides A data.q i).2
    (data.f.shape i)
  let pieces := fun i => (R i).C
  let z := mergeIndex A P parts
  have pair (i : TightIndex P parts) :
      ∃ B : (pieces (.inr i.val)).TightPair painted.paint a w pairCap, B.Contacts (a.μ/4) :=
    tight i.val i.property (R (.inr i.val))
  choose chosen contact using pair
  refine ⟨{
    paint := painted.paint
    I := TightIndex P parts
    O := LargeIndex P parts
    tightFinite := inferInstance
    largeFinite := inferInstance
    piece := fun i => pieces (z i)
    disjoint := data.f.piece_disjoint pieces (fun i => (R i).vertex) z
      (merge_injective A P parts)
    blank := data.f.piece_blank pieces (fun i => (R i).edge) painted z
      (merge_surjective A P parts)
    remaining := data.f.piece_remaining pieces (fun i => (R i).vertex) painted z
      (merge_surjective A P parts) data.exterior
    large := fun i => Classical.choice (large i.val i.property (R (.inr i.val)))
    p := pairCap
    u := a.μ/4
    scale := scale
    first := fun S => Classical.choice (first S (R (.inl S)))
    old := fun S => painted.old S.val (mem_union_left _ S.property)
    pair := chosen
    contact := contact
  }⟩

end
end TotalColoring.Prepared

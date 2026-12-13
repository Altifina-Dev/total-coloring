import TotalColoring.RetightDistinct
import TotalColoring.RetightScale
import TotalColoring.FlowPaint

/-! For each orientation the chosen final side occurs in the contact
family. Its boundary is the full load used in the painting estimates. -/

namespace TotalColoring

open Finset Extraction Host
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d K J : ℕ} {μ w L r ε : ℝ} {σ α : ℕ → ℝ} {A P : Finset (Finset V)}
    {parts : Finset V → Finset (Finset V)}

theorem Host.Parts.retight_load {I : Type} (F : Host.Parts I V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (reg : G.IsRegularOfDegree d) (i : I) :
    (F.load G i : ℝ) = ∑ x ∈ F.part i, ((d:ℝ) - degreeTo G (F.part (F.opposite i)) x) := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  exact eq_sub_of_add_eq (F.load_eq G reg i)

theorem Prepared.retight_origin (data : Prepared G d μ w L r ε σ α K J A P parts)
    (W : ↥P) (tight : parts W.val ≠ ∅) :
    TightBounds G d μ ε (exteriorSet G d μ A P parts) (data.q W).1 (data.q W).2 ∧
    TightBounds G d μ ε (exteriorSet G d μ A P parts) (data.q W).2 (data.q W).1 ∧
    (data.q W).1 ∈ tightFamily G d μ ε A P parts ∧
    (data.q W).2 ∈ tightFamily G d μ ε A P parts := by
  obtain ⟨S,T,pair,whole,x,y,left,right⟩ :=
    (data.good W).origin.resolve_right fun h => tight h.1
  have hs : S ∈ parts W.val := by simp [pair]
  have ht : T ∈ parts W.val := by simp [pair]
  refine ⟨left,right,mem_union_right _ (mem_filter.mpr ⟨mem_univ _,W.val,W.property,
    S,hs,T,ht,whole,x,?_⟩),mem_union_right _ (mem_filter.mpr ⟨mem_univ _,W.val,W.property,
    T,ht,S,hs,(union_comm _ _).trans whole,y,?_⟩)⟩
  · rw [← y]
    exact left
  · rw [← x]
    exact right

variable {a : CoreAllowances}
    (data : Prepared G d a.μ w L r ε σ α K J A P parts)
    (paint : data.f.family.Painted G d (exteriorSet G d a.μ A P parts)
      (tightFamily G d a.μ ε A P parts) (a.μ/4))
    (reg : G.IsRegularOfDegree d) (scale : RetightScale a w ε d)

include paint reg scale in
theorem Prepared.retight_boundary (Z : Piece G) (U : Finset (Fin Z.n))
    (i : PairFamily.Index (sides A data.q))
    (mapped : U.map Z.inclusion.toEmbedding = data.f.family.part i)
    (tight : TightBounds G d a.μ ε (exteriorSet G d a.μ A P parts)
      (data.f.family.part i) (data.f.family.part (data.f.family.opposite i)))
    (c : Fin (d+2)) :
    (Z.boundaryCount paint.paint U c : ℝ) + 2*((pairCap:ℝ)+6) + pairCap ≤ w*d := by
  refine scale.paired ?_ (paint.all Z U i mapped c)
  rw [data.f.family.retight_load G reg]
  exact tight.boundary

end
end TotalColoring

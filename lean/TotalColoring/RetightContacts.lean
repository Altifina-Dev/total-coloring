import TotalColoring.RetightData
import TotalColoring.SlotsPairLayout

/-! Transport the degree and contact estimates from a final side to
its numbering in the retained piece. -/

namespace TotalColoring

open Finset Extraction Host
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d K J : ℕ} {μ w L r ε : ℝ} {σ α : ℕ → ℝ} {A P : Finset (Finset V)}
    {parts : Finset V → Finset (Finset V)}

variable {a : CoreAllowances} {S T X : Finset V}
    {C : Piece G} {U : Finset (Fin C.n)} (scale : RetightScale a w ε d)
    (tight : TightBounds G d a.μ ε X S T)

omit [Fintype V]
include scale tight

theorem RetightScale.side_size :
    (1-100*w)*d ≤ (S.card:ℝ) ∧ (S.card:ℝ) ≤ (1+100*w)*d := by
  have fit := mul_le_mul_of_nonneg_right scale.size (Nat.cast_nonneg (α := ℝ) d)
  obtain ⟨first,last⟩ := abs_le.mp tight.size
  exact ⟨by linarith only [first,fit],by linarith only [last,fit]⟩

theorem RetightScale.side_total
    (mapped : U.map C.inclusion.toEmbedding = S)
    (deg : let _ := C.adj
           ∀ x ∈ U, (C.H.degree x : ℝ) = degreeTo G T (C.inclusion x)) :
    let _ := C.adj
    (U.card:ℝ)*d - 100*w*(d:ℝ)^2 ≤ ∑ x ∈ U, (C.H.degree x : ℝ) := by
  let _ := C.adj
  have cost := tight.boundary
  rw [← mapped,sum_map,sum_sub_distrib,sum_const,nsmul_eq_mul] at cost
  have fit : 2*ε ≤ 100*w := by linarith only [scale.size,scale.ep]
  have eq : ∑ x ∈ U, (C.H.degree x : ℝ) = ∑ x ∈ U,
      degreeTo G T (C.inclusion.toEmbedding x) := sum_congr rfl deg
  change (U.card:ℝ)*d - 100*w*(d:ℝ)^2 ≤ ∑ x ∈ U, (C.H.degree x : ℝ)
  rw [eq]
  linarith only [cost,mul_le_mul_of_nonneg_right fit (sq_nonneg (d:ℝ))]

omit scale tight [DecidableRel G.Adj] in
theorem Piece.mapped_image (mapped : U.map C.inclusion.toEmbedding = S) :
    U.image (fun x => C.inclusion x) = S := by
  ext x
  rw [← mapped,mem_image,mem_map]
  rfl

end
end TotalColoring

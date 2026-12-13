import TotalColoring.SlotsTight
import TotalColoring.SlotsMixedBipartite

/-!
# Placement estimates on the image of a retained part

An exposed neighbour cannot be a neighbour in the blank retained
graph. Summing this observation over the part bounds the total number
of exposures. The inclusion identifies the vertices hit by an edge of
a fixed colour with those counted on the boundary of the piece.
-/

namespace TotalColoring.Paint

open Finset SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {d : ℕ} (B : Paint G d)

/-- The four local estimates used by the simultaneous placement theorem. -/
structure PartBounds [Fintype V] (T : Finset V) (μ u w : ℝ) : Prop where
  degree : ∀ v ∈ T, ((B.exposed v).card : ℝ) ≤ μ * d
  total : (∑ v ∈ T, ((B.exposed v).card : ℝ)) ≤ 100 * w * (d : ℝ) ^ 2
  edges : ∀ a, ((T.filter fun v => B.incident v a).card : ℝ) ≤ 200 * w * d + u * d / 8
  old : ∀ a, ((T.filter fun v => B.adjacentColor v a).card : ℝ) ≤ (1 - u / 2) * d

variable [DecidableEq V] (C : Piece G) (S : Finset (Fin C.n))

theorem incident_card_eq (a : Fin (d + 2)) :
    ((S.image fun x => C.inclusion x).filter fun v => B.incident v a).card =
      C.boundaryCount B S a := by
  rw [filter_image, card_image_of_injective _
    (show Function.Injective (fun x => C.inclusion x) from C.inclusion.injective)]
  unfold Piece.boundaryCount
  exact congrArg Finset.card (filter_congr fun _ _ => Iff.rfl)

variable [Fintype V] [DecidableRel G.Adj] {μ u w : ℝ}
  (reg : G.IsRegularOfDegree d)
  (blank : ∀ e, B.edge (C.inclusion.toLineGraphEmbedding e) = none)
  (empty : ∀ x, B.vertex (C.inclusion x) = none)

include reg blank empty in
theorem exposed_image_degree
    (degree : let _ := C.adj
              ∀ x ∈ S, (1 - μ) * d ≤ (C.H.degree x : ℝ)) :
    ∀ v ∈ S.image (fun x => C.inclusion x), ((B.exposed v).card : ℝ) ≤ μ * d := by
  let _ := C.adj
  intro v hv
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
  have bound : ((B.exposed (C.inclusion x)).card : ℝ) + C.H.degree x ≤ d := by
    exact_mod_cast B.exposed_le C.inclusion reg blank empty x
  linarith only [bound, degree x hx]

include reg blank empty in
theorem exposed_image_total
    (total : let _ := C.adj
             (S.card : ℝ) * d - 100 * w * (d : ℝ) ^ 2 ≤ ∑ x ∈ S, (C.H.degree x : ℝ)) :
    (∑ v ∈ S.image (fun x => C.inclusion x), ((B.exposed v).card : ℝ)) ≤
      100 * w * (d : ℝ) ^ 2 := by
  let _ := C.adj
  have bound (x : Fin C.n) : ((B.exposed (C.inclusion x)).card : ℝ) + C.H.degree x ≤ d := by
    exact_mod_cast B.exposed_le C.inclusion reg blank empty x
  have sum := sum_le_sum (s := S) (fun x _ => bound x)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at sum
  rw [sum_image (show Set.InjOn (fun x => C.inclusion x) (S : Set (Fin C.n))
    from C.inclusion.injective.injOn)]
  linarith only [sum, total]

include reg blank empty in
theorem partBounds_of_piece
    (degree : let _ := C.adj
              ∀ x ∈ S, (1 - μ) * d ≤ (C.H.degree x : ℝ))
    (total : let _ := C.adj
             (S.card : ℝ) * d - 100 * w * (d : ℝ) ^ 2 ≤ ∑ x ∈ S, (C.H.degree x : ℝ))
    (edges : ∀ a, (C.boundaryCount B S a : ℝ) ≤ 200 * w * d + u * d / 8)
    (old : ∀ a, (((S.image fun x => C.inclusion x).filter
      fun v => B.adjacentColor v a).card : ℝ) ≤ (1 - u / 2) * d) :
    B.PartBounds (S.image fun x => C.inclusion x) μ u w := by
  refine ⟨B.exposed_image_degree C S reg blank empty degree,
    B.exposed_image_total C S reg blank empty total, ?_, old⟩
  intro a
  rw [B.incident_card_eq C S a]
  exact edges a

end TotalColoring.Paint

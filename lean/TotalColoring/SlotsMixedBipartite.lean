import TotalColoring.Ordinary
import TotalColoring.SlotsPairedInput

/-!
# Large bipartite pieces before vertex coloring

The two boundary counts determine the signed discrepancy, hence also the
number of common vertex colors required. Both are unchanged when Paint
extends the vertex coloring. This lets the paired construction supply
the same local interface as the ordinary construction.
-/

namespace TotalColoring.Piece

open Conformability SimpleGraph Finset Overfull LargeCore
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {d : ℕ} {a : CoreAllowances}
  {L : ℝ} {J : ℕ}

noncomputable def boundaryCount (C : Piece G) (B : Paint G d) (S : Finset (Fin C.n))
    (c : Fin (d + 2)) : ℕ := (S.filter fun x => C.hits B x c).card

noncomputable def discrepancy (C : Piece G) (B : Paint G d)
    (X Y : Finset (Fin C.n)) (c : Fin (d + 2)) : ℤ :=
  (C.boundaryCount B X c : ℤ) - C.boundaryCount B Y c - ((X.card : ℤ) - Y.card)

/-- Only edges across the parts must be retained. Edges within a part
are permitted and count as boundary edges. -/
structure Bipartite (C : Piece G) (B : Paint G d) (a : CoreAllowances) (L : ℝ) (J : ℕ) where
  X : Finset (Fin C.n)
  Y : Finset (Fin C.n)
  shape : C.shape = .bipartite X Y
  cross : ∀ x ∈ X, ∀ y ∈ Y, G.Adj (C.inclusion x) (C.inclusion y) → C.H.Adj x y
  t : LargeCoreType
  typeBound : t.j ≤ J
  α : ℝ
  nonneg : 0 ≤ α
  small : α ≤ a.η t.j
  tiny : a.η t.j ≤ 1 / 100
  thin : α * (⌈40 * (L + 2)⌉₊ : ℝ) ≤ 1 / 100
  sparse : 10 * α * t.j ≤ 1
  size : d ≤ t.j * (min X.card Y.card - d)
  order : ((max X.card Y.card : ℕ) : ℝ) ≤ (L + 2) * d
  degree : let _ := C.adj
           ∀ x, (1 - α) * d ≤ (C.H.degree x : ℝ)
  walks : let _ := C.adj
          ∀ u v, C.shape.admissible u v →
            (C.shape.size : ℝ) ^ (t.length - 1) / t.j ≤
              ((C.H.finsetWalkLength t.length u v).card : ℝ)
  left : ∀ c, (C.boundaryCount B X c : ℝ) + α * (L + 2) * d ≤ a.η t.j * d
  right : ∀ c, (C.boundaryCount B Y c : ℝ) + α * (L + 2) * d ≤ a.η t.j * d
  total : ((∑ c, (C.discrepancy B X Y c).natAbs : ℕ) : ℝ) ≤
    11 / 10 * d + 1 / 100 * (max X.card Y.card : ℕ)

namespace Bipartite

variable {B : Paint G d} {C : Piece G} (b : C.Bipartite B a L J)

noncomputable def required : ℕ := (∑ c, (C.discrepancy B b.X b.Y c).natAbs) / 2

def cap (g : Fin C.n → Fin (d + 2)) : Prop :=
  Paired.Coverage b.X b.Y ⌈40 * (L + 2)⌉₊ b.required g

theorem need : 100 * b.required ≤ 55 * d + max b.X.card b.Y.card := by
  have two : 2 * b.required ≤ ∑ c, (C.discrepancy B b.X b.Y c).natAbs := by
    unfold required
    omega
  have le : 2 * (b.required : ℝ) ≤ 11 / 10 * d + 1 / 100 * (max b.X.card b.Y.card : ℕ) :=
    le_trans (by exact_mod_cast two) b.total
  exact_mod_cast (show 100 * (b.required : ℝ) ≤ 55 * d + ((max b.X.card b.Y.card : ℕ) : ℝ)
    by linarith only [le, Nat.cast_nonneg (α := ℝ) (max b.X.card b.Y.card)])

theorem choose [Fintype V] [DecidableRel G.Adj] (reg : G.IsRegularOfDegree d)
    (big : 100 ≤ L + 2) (large : uniformThreshold (L + 2) J ≤ d)
    (blank : ∀ e, B.edge (C.inclusion.toLineGraphEmbedding e) = none)
    (old : V → Option (Fin (d + 2))) :
    ∃ f : Fin C.n → Fin (d + 2),
      (∀ x y, G.Adj (C.inclusion x) (C.inclusion y) → f x ≠ f y) ∧
      (∀ x y, G.Adj (C.inclusion x) y → y ∉ Set.range C.inclusion → old y ≠ some (f x)) ∧
      (∀ x (e : G.edgeSet), C.inclusion x ∈ e.val → B.edge e ≠ some (f x)) ∧ b.cap f := by
  let _ := C.adj
  have threshold' := (threshold_le (K := L + 2) b.typeBound).trans large
  have hd : 100 ≤ d := (max_le_iff.mp (max_le_iff.mp threshold').2).1
  have fits : (CoreShape.bipartite b.X b.Y).fits C.H := b.shape ▸ C.fits
  obtain ⟨col, outside, edges, inside, counts⟩ :=
    Paired.vertex_assignment C.H reg C.inclusion old B.edge blank fits b.cross hd
      (by linarith only [big] : 0 < L + 2) (b.small.trans b.tiny)
      b.degree b.size b.sparse b.order b.need
  exact ⟨col, inside, outside, edges, counts⟩

theorem input [Fintype V] [DecidableRel G.Adj] (reg : G.IsRegularOfDegree d)
    (big : 100 ≤ L + 2) (enough : a.Enough L J d)
    {Q : PartialTotalColoring G (Fin (d + 2))} (same : Q.edge = B.edge)
    (low : b.cap (fun x => Q.vertex (C.inclusion x)))
    {u : V → Fin (d + 2)} (ok : ∀ x, Q.Free x (u x)) (exactAt : (C.assign ok).ExactAt) :
    (C.assign ok).BipartiteInput a L J := by
  have pos : 0 < d := by
    by_contra! h
    have err := enough.tightError
    rw [show d = 0 by omega, Nat.cast_zero, mul_zero] at err
    norm_num at err
  have size : d ≤ min b.X.card b.Y.card := by
    by_contra! h
    have gap := b.size
    rw [Nat.sub_eq_zero_of_le h.le, mul_zero] at gap
    omega
  have hits (S : Finset (Fin C.n)) (c) :
      (C.assign ok).boundaryCount S c = C.boundaryCount B S c := by
    unfold AssignedCore.boundaryCount AssignedCore.hit boundaryCount Piece.hits
    rw [same]
    rfl
  have eq : (C.assign ok).discrepancy b.X b.Y = C.discrepancy B b.X b.Y := by
    ext c
    unfold AssignedCore.discrepancy discrepancy
    rw [hits, hits]
    rfl
  refine (C.assign ok).large_bipartite_input_of_coverage reg exactAt pos big enough
    b.shape C.fits b.t b.typeBound b.nonneg b.small b.tiny b.thin size b.order
    b.degree b.walks ?_ ?_ ?_ ?_
  · intro c
    rw [hits]
    exact b.left c
  · intro c
    rw [hits]
    exact b.right c
  · rw [eq]
    exact b.total
  · unfold AssignedCore.halfDiscrepancy
    rw [eq]
    exact low

end Bipartite
end TotalColoring.Piece

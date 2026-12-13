import TotalColoring.Sequence

/-! Section 11. Assemble an arbitrary finite collection of large ordinary
cores using only local degree, walk and boundary data. Vertex colors
on these cores are outputs of the construction. -/

namespace TotalColoring

open Conformability SimpleGraph Finset LargeCore
open scoped Classical

variable {V I : Type} {G : SimpleGraph V} {d : ℕ} {a : CoreAllowances}
  {L : ℝ} {J : ℕ}

namespace Piece

def hits (C : Piece G) (B : Paint G d) (x : Fin C.n) (c : Fin (d + 2)) : Prop :=
  ∃ e : G.edgeSet, C.inclusion x ∈ e.val ∧ B.edge e = some c

/-- All information here precedes the choice of vertex and unused colors. -/
structure Ordinary (C : Piece G) (B : Paint G d) (a : CoreAllowances) (L : ℝ) (J : ℕ) where
  shape : C.shape = .ordinary
  induced : ∀ x y, G.Adj (C.inclusion x) (C.inclusion y) → C.H.Adj x y
  t : LargeCoreType
  typeBound : t.j ≤ J
  α : ℝ
  small : α ≤ a.η t.j
  thin : a.η t.j ≤ 1 / 100
  sparse : 4 * α ≤ savings (L + 2) t.j
  size : d ≤ t.j * (C.n - d)
  order : (C.n : ℝ) ≤ (L + 2) * d
  degree : let _ := C.adj
           ∀ x, (1 - α) * d ≤ (C.H.degree x : ℝ)
  walks : let _ := C.adj
          ∀ x y, (C.n : ℝ) ^ (t.length - 1) / t.j ≤
            ((C.H.finsetWalkLength t.length x y).card : ℝ)
  boundary : ∀ c, ((univ.filter (fun x => C.hits B x c)).card : ℝ) ≤ a.η t.j * d

namespace Ordinary

variable {B : Paint G d} {C : Piece G} (o : C.Ordinary B a L J)

/-- The only condition on the chosen colors needed for the slot theorem. -/
def cap (g : Fin C.n → Fin (d + 2)) : Prop :=
  ∀ c, (univ.filter fun x => g x = c).card ≤ ⌈4 * (L + 2) / savings (L + 2) o.t.j⌉₊

theorem choose [Fintype V] [DecidableRel G.Adj] (reg : G.IsRegularOfDegree d)
    (big : 100 ≤ L + 2) (large : uniformThreshold (L + 2) J ≤ d)
    (blank : ∀ e, B.edge (C.inclusion.toLineGraphEmbedding e) = none)
    (old : V → Option (Fin (d + 2))) :
    ∃ f : Fin C.n → Fin (d + 2),
      (∀ x y, G.Adj (C.inclusion x) (C.inclusion y) → f x ≠ f y) ∧
      (∀ x y, G.Adj (C.inclusion x) y → y ∉ Set.range C.inclusion → old y ≠ some (f x)) ∧
      (∀ x (e : G.edgeSet), C.inclusion x ∈ e.val → B.edge e ≠ some (f x)) ∧ o.cap f := by
  let _ := C.adj
  have enough := (threshold_le (K := L + 2) o.typeBound).trans large
  obtain ⟨col, outside, edges, counts⟩ :=
    LargeCore.vertex_assignment C.H reg C.inclusion o.induced old B.edge blank big o.t
      (by simpa using o.size) (by simpa using o.order) enough (by simpa using o.walks)
      o.sparse o.degree
  exact ⟨col, fun x y adj => col.valid (o.induced x y adj), outside, edges, counts⟩

theorem input (big : 100 ≤ L + 2) (large : uniformThreshold (L + 2) J ≤ d)
    {Q : PartialTotalColoring G (Fin (d + 2))} (same : Q.edge = B.edge)
    (low : o.cap (fun x => Q.vertex (C.inclusion x)))
    {u : V → Fin (d + 2)} (ok : ∀ x, Q.Free x (u x)) :
    (C.assign ok).LargeOrdinaryInput a L J := by
  refine (C.assign ok).large_input_of_cap big o.shape o.t o.typeBound
    ((threshold_le o.typeBound).trans large) o.small o.thin o.sparse o.size o.order
    o.degree o.walks ?_ low
  intro c
  have eq : (C.assign ok).boundaryCount univ c =
      (univ.filter fun x => C.hits B x c).card := by
    unfold AssignedCore.boundaryCount AssignedCore.hit hits
    rw [same]
    rfl
  rw [eq]
  exact o.boundary c

end Ordinary
end Piece

theorem Paint.large_ordinary [Fintype I] [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) (big : 100 ≤ L + 2) (large : uniformThreshold (L + 2) J ≤ d)
    (B : Paint G d) (C : I → Piece G) (data : ∀ i, (C i).Ordinary B a L J)
    (blank : ∀ i e, B.edge ((C i).inclusion.toLineGraphEmbedding e) = none)
    (separate : ∀ i j x y, (C i).inclusion x = (C j).inclusion y → i = j)
    (remaining : ∀ v, B.vertex v = none ↔ ∃ i x, (C i).inclusion x = v) :
    ∃ Q : PartialTotalColoring G (Fin (d + 2)), Q.edge = B.edge ∧
      (∀ v c, B.vertex v = some c → Q.vertex v = c) ∧
      ∀ {u : V → Fin (d + 2)} (ok : ∀ x, Q.Free x (u x)) i,
        ((C i).assign ok).LargeOrdinaryInput a L J := by
  obtain ⟨Q, eq, old, counts⟩ :=
    B.simultaneous C (fun i => (data i).cap) separate remaining
      (fun i => (data i).choose reg big large (blank i))
  exact ⟨Q, eq, old, fun {_} ok i => (data i).input big large eq (counts i) ok⟩

end TotalColoring

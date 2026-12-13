import TotalColoring.VertexStage

/-!
# Keeping exactly the edges between two prescribed sides

Number the union of the sides once. Equal sides give the induced graph.
For distinct sides only edges running from one side to the other survive.
-/

namespace TotalColoring

open SimpleGraph Finset Overfull
open scoped Classical

noncomputable section

variable {V : Type}

structure Retained (G : SimpleGraph V) (S T : Finset V) where
  C : Piece G
  X : Finset (Fin C.n)
  Y : Finset (Fin C.n)
  left : X.map C.inclusion.toEmbedding = S
  right : Y.map C.inclusion.toEmbedding = T
  union : X ∪ Y = univ
  ordinary : S = T → C.shape = .ordinary
  paired : S ≠ T → C.shape = .bipartite X Y
  adj : ∀ x y, C.H.Adj x y ↔ G.Adj (C.inclusion x) (C.inclusion y) ∧
    ((x ∈ X ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ X))

namespace Retained

def make (G : SimpleGraph V) (S T : Finset V) (shape : S = T ∨ Disjoint S T) :
    Retained G S T := by
  let U := S ∪ T
  let e := U.equivFin.symm
  let f : Fin U.card ↪ V := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  let side (A : Finset V) := univ.filter (fun i => f i ∈ A)
  have mem (A : Finset V) (i) : i ∈ side A ↔ f i ∈ A := by simp [side]
  have image (A : Finset V) (ha : A ⊆ U) : (side A).map f = A := by
    ext v
    rw [mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (mem A i).mp hi
    · intro hv
      obtain ⟨i, hi⟩ := e.surjective ⟨v, ha hv⟩
      have eq : f i = v := congrArg Subtype.val hi
      exact ⟨i, (mem A i).mpr (eq.symm ▸ hv), eq⟩
  have cover : side S ∪ side T = univ := by
    apply eq_univ_of_forall
    intro i
    rw [mem_union, mem, mem]
    exact mem_union.mp (show f i ∈ U from (e i).property)
  let H : SimpleGraph (Fin U.card) := {
    Adj := fun i j => G.Adj (f i) (f j) ∧
      ((i ∈ side S ∧ j ∈ side T) ∨ (i ∈ side T ∧ j ∈ side S))
    symm := by
      constructor
      rintro i j ⟨h, p | p⟩
      · exact ⟨h.symm, .inr p.symm⟩
      · exact ⟨h.symm, .inl p.symm⟩
    loopless := ⟨by intro i; simp⟩ }
  let incl : H.Copy G := ⟨⟨f, fun h => h.1⟩, f.injective⟩
  let tag : CoreShape (Fin U.card) :=
    if S = T then .ordinary else .bipartite (side S) (side T)
  have fits : tag.fits H := by
    dsimp [tag]
    split
    · trivial
    · next ne =>
      refine ⟨disjoint_left.mpr ?_, cover, fun _ _ h => h.2⟩
      exact fun i hi hj => disjoint_left.mp (shape.resolve_left ne)
        ((mem S i).mp hi) ((mem T i).mp hj)
  let P : Piece G := ⟨U.card, H, Classical.decRel _, incl, tag, fits⟩
  exact ⟨P, side S, side T, image S subset_union_left, image T subset_union_right, cover,
    fun eq => ite_eq_left eq, fun ne => ite_eq_right ne, fun _ _ => Iff.rfl⟩

variable {G : SimpleGraph V} {S T : Finset V} (R : Retained G S T)

theorem mem_left (x : Fin R.C.n) : R.C.inclusion x ∈ S ↔ x ∈ R.X := by
  simpa only [R.left] using! (mem_map' R.C.inclusion.toEmbedding (a := x) (s := R.X))

theorem mem_right (x : Fin R.C.n) : R.C.inclusion x ∈ T ↔ x ∈ R.Y := by
  simpa only [R.right] using! (mem_map' R.C.inclusion.toEmbedding (a := x) (s := R.Y))

theorem left_card : R.X.card = S.card := by simpa only [card_map] using congrArg card R.left

theorem right_card : R.Y.card = T.card := by simpa only [card_map] using congrArg card R.right

theorem cross (x) (hx : x ∈ R.X) (y) (hy : y ∈ R.Y)
    (h : G.Adj (R.C.inclusion x) (R.C.inclusion y)) : R.C.H.Adj x y :=
  (R.adj x y).mpr ⟨h, .inl ⟨hx, hy⟩⟩

theorem sides (eq : S = T) : R.X = R.Y := by
  ext x
  rw [← R.mem_left, ← R.mem_right]
  exact iff_of_eq (congrArg (R.C.inclusion x ∈ ·) eq)

theorem left_univ (eq : S = T) : R.X = univ := by
  simpa only [← R.sides eq, union_idempotent] using R.union

theorem right_univ (eq : S = T) : R.Y = univ := (R.sides eq).symm.trans (R.left_univ eq)

theorem order (eq : S = T) : R.C.n = S.card := by
  rw [← R.left_card, R.left_univ eq, card_univ, Fintype.card_fin]

theorem induced (eq : S = T) (x y)
    (h : G.Adj (R.C.inclusion x) (R.C.inclusion y)) : R.C.H.Adj x y :=
  R.cross x (by rw [R.left_univ eq]; exact mem_univ _) y
    (by rw [R.right_univ eq]; exact mem_univ _) h

theorem apart (ne : S ≠ T) : Disjoint R.X R.Y := by
  have h := R.C.fits
  rw [R.paired ne] at h
  exact h.1

theorem shape_size : R.C.shape.size = max S.card T.card := by
  by_cases eq : S = T
  · rw [R.ordinary eq, CoreShape.size, Fintype.card_fin, R.order eq, eq, max_self]
  · rw [R.paired eq, CoreShape.size, R.left_card, R.right_card]

theorem admissible (x y : Fin R.C.n) :
    R.C.shape.admissible x y ↔ x ∈ R.X ∧ y ∈ R.Y := by
  by_cases eq : S = T
  · simp [R.ordinary eq, CoreShape.admissible, R.left_univ eq, R.right_univ eq]
  · rw [R.paired eq]
    rfl

end Retained
end
end TotalColoring

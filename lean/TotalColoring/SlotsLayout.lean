import TotalColoring.SlotsPlacementBounds

/-! Local slot plans on retained pieces and their simultaneous realization. -/

namespace TotalColoring

open Conformability SimpleGraph Finset Tight
open scoped Classical

variable {V R : Type} [Fintype V] {G : SimpleGraph V} {d m : ℕ} {μ u w : ℝ}
    {B : Paint G d}

structure Piece.Layout (C : Piece G) (B : Paint G d) (μ u w : ℝ) (m : ℕ)
    (test : PartialTotalColoring G (Fin (d + 2)) → Prop) where
  I : Type
  finite : Fintype I
  X : I → Type
  slots : ∀ i, Fintype (X i)
  F : (Σ i, X i) → Finset V
  name : ∀ i, X i → Fin (d + 2)
  cover : ∀ v, (∃ p, v ∈ F p) ↔ ∃ z, C.inclusion z = v
  apart : ∀ p q v, v ∈ F p → v ∈ F q → p = q
  small : ∀ p, (F p).card ≤ 2
  indep : ∀ p x y, x ∈ F p → y ∈ F p → ¬G.Adj x y
  retained : ∀ p q x y, C.inclusion x ∈ F p → C.inclusion y ∈ F q → C.H.Adj x y →
    (p.1 = q.1 ∧ Function.Injective (name p.1)) ∨ ∀ a b, name p.1 a ≠ name q.1 b
  size : let _ := slots
         ∀ i, |(Fintype.card (X i) : ℝ) - d| ≤ 100 * w * d
  cap : let _ := slots
        ∀ i a, (univ.filter fun s => name i s = a).card ≤ m
  bounds : let _ := slots
           ∀ i, B.PartBounds (part F i) μ u w
  input : ∀ (f : ∀ i, Equiv.Perm (X i)) (Q : PartialTotalColoring G (Fin (d + 2))),
    Q.edge = B.edge → (∀ p v, v ∈ F p → Q.vertex v = paint name f p) → test Q

namespace Piece.Layout

variable (C : R → Piece G) (test : R → PartialTotalColoring G (Fin (d + 2)) → Prop)
    (P : ∀ i, (C i).Layout B μ u w m (test i))

omit [Fintype V] in
private theorem endpoints (D : Piece G) (v w : V) (adj : G.Adj v w)
    (e : D.H.edgeSet) (eq : D.inclusion.toLineGraphEmbedding e = ⟨s(v, w), adj⟩) :
    ∃ x y, D.inclusion x = v ∧ D.inclusion y = w ∧ D.H.Adj x y := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ x y =>
    have es : s(D.inclusion x, D.inclusion y) = s(v, w) := congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp es with h | h
    · exact ⟨x, y, h.1, h.2, he⟩
    · exact ⟨y, x, h.2, h.1, (D.H.mem_edgeSet.mp he).symm⟩

include P in
theorem realize [Fintype R] (h : PlacementScale d m μ u w)
    (sep : ∀ i j x y, (C i).inclusion x = (C j).inclusion y → i = j)
    (empty : ∀ i x, B.vertex ((C i).inclusion x) = none)
    (closed : ∀ i x (e : G.edgeSet), (C i).inclusion x ∈ e.val → B.edge e = none →
      ∃ f, (C i).inclusion.toLineGraphEmbedding f = e) :
    ∃ B' : Paint G d, B'.edge = B.edge ∧
      (∀ v, B'.vertex v = none ↔ B.vertex v = none ∧ ¬∃ i x, (C i).inclusion x = v) ∧
      (∀ v a, B.vertex v = some a → B'.vertex v = some a) ∧
      ∀ Q : PartialTotalColoring G (Fin (d + 2)), Q.edge = B'.edge →
        (∀ v a, B'.vertex v = some a → Q.vertex v = a) → ∀ i, test i Q := by
  let fi : ∀ i, Fintype (P i).I := fun i => (P i).finite
  let K := Σ i, (P i).I
  let X : K → Type := fun k => (P k.1).X k.2
  let fs : ∀ k, Fintype (X k) := fun k => (P k.1).slots k.2
  let F : (Σ k, X k) → Finset V := fun t => (P t.1.1).F ⟨t.1.2, t.2⟩
  let name : ∀ k, X k → Fin (d + 2) := fun k => (P k.1).name k.2
  have inside (t : Σ k, X k) (v) (hv : v ∈ F t) : ∃ z, (C t.1.1).inclusion z = v :=
    ((P t.1.1).cover v).mp ⟨⟨t.1.2, t.2⟩, hv⟩
  have cover (v) : (∃ t, v ∈ F t) ↔ ∃ i x, (C i).inclusion x = v := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t.1.1, inside t v ht⟩
    · rintro ⟨i, x, hx⟩
      obtain ⟨⟨k, a⟩, ha⟩ := ((P i).cover v).mpr ⟨x, hx⟩
      exact ⟨⟨⟨i, k⟩, a⟩, ha⟩
  have apart : ∀ t s v, v ∈ F t → v ∈ F s → t = s := by
    rintro ⟨⟨i, k⟩, a⟩ ⟨⟨j, l⟩, b⟩ v ha hb
    obtain ⟨x, hx⟩ := inside _ _ ha
    obtain ⟨y, hy⟩ := inside _ _ hb
    obtain rfl := sep i j x y (hx.trans hy.symm)
    exact congrArg (fun q : Σ k, (P i).X k => (⟨⟨i, q.1⟩, q.2⟩ : Σ k, X k))
      ((P i).apart ⟨k, a⟩ ⟨l, b⟩ v ha hb)
  have guard : ∀ t s v z, v ∈ F t → z ∈ F s → ∀ adj : G.Adj v z,
      B.edge ⟨s(v, z), adj⟩ = none →
      (t.1 = s.1 ∧ Function.Injective (name t.1)) ∨ ∀ a b, name t.1 a ≠ name s.1 b := by
    rintro ⟨⟨i, k⟩, a⟩ ⟨⟨j, l⟩, b⟩ v z ha hb adj free
    obtain ⟨x, hx⟩ := inside _ _ ha
    obtain ⟨y, hy⟩ := inside _ _ hb
    obtain ⟨e, he⟩ := closed i x ⟨s(v, z), adj⟩ (by rw [hx]; exact Sym2.mem_mk_left _ _) free
    obtain ⟨x', y', ex, ey, edge⟩ := endpoints (C i) v z adj e he
    obtain rfl := sep i j y' y (ey.trans hy.symm)
    rcases (P i).retained ⟨k, a⟩ ⟨l, b⟩ x' y' (ex.symm ▸ ha) (ey.symm ▸ hb) edge with same | diff
    · exact .inl ⟨congrArg (Sigma.mk i) same.1, same.2⟩
    · exact .inr diff
  have bounds (k : K) : B.PartBounds (part F k) μ u w := (P k.1).bounds k.2
  have blank (t v) (hv : v ∈ F t) : B.vertex v = none := by
    obtain ⟨x, rfl⟩ := inside t v hv
    exact empty _ x
  obtain ⟨B', f, eq, placed, old, left⟩ := B.assign_tight_of_bounds F name h apart
    (fun t => (P t.1.1).small ⟨t.1.2, t.2⟩) blank
    (fun t => (P t.1.1).indep ⟨t.1.2, t.2⟩) guard
    (fun k => (P k.1).size k.2) (fun k => (P k.1).cap k.2)
    (fun k => (bounds k).edges) (fun k => (bounds k).old)
    (fun t v hv => (bounds t.1).degree v (mem_biUnion.mpr ⟨t.2, mem_univ _, hv⟩))
    (fun k => (bounds k).total)
  refine ⟨B', eq, fun v => by rw [left, cover], old, fun Q edges keep i => ?_⟩
  apply (P i).input (fun k => f ⟨i, k⟩) Q (edges.trans eq)
  rintro ⟨k, a⟩ v hv
  exact keep _ _ (placed ⟨⟨i, k⟩, a⟩ v hv)

end Piece.Layout
end TotalColoring

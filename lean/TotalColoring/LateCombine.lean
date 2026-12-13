import TotalColoring.LateVizing

/-! The early color classes determine the degrees still to be
colored at exterior vertices. Color those remaining edges and keep
the two palettes disjoint by using their sum as a color type. -/

namespace TotalColoring.Oriented.System

open Finset
open scoped Classical

namespace Classes

variable {V C E : Type} {L : SimpleGraph V} (M : Classes L C) (A : Classes M.remainder E)

def join : Classes L (C ⊕ E) where
  edge := Sum.elim M.edge A.edge
  sub := by
    rintro (c | c) x y h
    · exact M.sub h
    · exact (A.sub h).1
  symm := by
    rintro (c | c) x y h
    · exact M.symm h
    · exact A.symm h
  unique := by
    rintro (c | c) x y z h k
    · exact M.unique h k
    · exact A.unique h k
  color := by
    rintro (c | c) (d | d) x y h k
    · exact congrArg Sum.inl (M.color h k)
    · exact ((A.sub k).2 c h).elim
    · exact ((A.sub h).2 d k).elim
    · exact congrArg Sum.inr (A.color h k)

theorem join_cover (cover : ∀ x y, M.remainder.Adj x y → ∃ c, A.edge c x y) :
    ∀ x y, L.Adj x y → ∃ c, (M.join A).edge c x y := by
  intro x y adj
  by_cases early : ∃ c, M.edge c x y
  · obtain ⟨c, hit⟩ := early
    exact ⟨.inl c, hit⟩
  · obtain ⟨c, hit⟩ := cover x y ⟨adj, fun a h => early ⟨a, h⟩⟩
    exact ⟨.inr c, hit⟩

theorem join_free_inl (c : C) (x : V) : (M.join A).free (.inl c) x ↔ M.free c x := Iff.rfl

theorem join_free_inr (c : E) (x : V) : (M.join A).free (.inr c) x ↔ A.free c x := Iff.rfl

end Classes

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d R p : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {parts : Finset (Finset Z)}
    {j : Z ↪ V} {D : System C S n (τ₁ / d) τ} {h : D.Link G X parts j w θ B}
    {T : (D.menu h).Parameters R} {L : SimpleGraph V} [DecidableRel L.Adj] {M : Classes L C}

theorem Separated.late_classes (pre : Separated h T M)
    (balance : ∀ v ∈ S, L.degree v + 2 = Fintype.card C + p)
    (outside : ∀ v ∉ S, M.remainder.degree v + 1 ≤ p) :
    ∃ A : Classes M.remainder (Fin p),
      (∀ x y, M.remainder.Adj x y → ∃ c, A.edge c x y) ∧
      ∀ v ∈ S, M.paint v = none → (univ.filter fun c => A.free c v).card = 2 := by
  have bound (v : V) : M.remainder.degree v + 1 ≤ p := by
    by_cases hv : v ∈ S
    · exact M.remainder_le v (balance v hv) (pre.unique v hv)
    · exact outside v hv
  obtain ⟨A, cover⟩ := vizing_classes bound
  exact ⟨A, cover, fun v hv blank =>
    A.two_free cover v (M.remainder_none v (balance v hv) blank)⟩

end TotalColoring.Oriented.System

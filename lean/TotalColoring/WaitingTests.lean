import TotalColoring.Holders
import TotalColoring.LatePaint

/-! Test the exterior neighbors of every vertex of the original
graph and the constraint graph. The number of tests through a site
is bounded in terms of the degree, independently of the order. -/

namespace TotalColoring.Oriented.System

open Finset Extraction Selection
open scoped Classical
noncomputable section

variable {Z V C : Type} [Fintype Z] {n d : ℕ}

def tests (C : Type) (n : ℕ) (j : Z ↪ V) (X : Finset Z) (G J : SimpleGraph Z)
    (i : Bool × Z) : Finset (Site V C n) :=
  (X.filter ((if i.1 then G else J).Adj i.2)).map (j.trans (embed V C (Route V n)))

private theorem small_set (G : SimpleGraph Z)
    (maxdeg : ∀ x, G.degree x ≤ d) (X : Finset Z) (x : Z) :
    (X.filter (G.Adj x)).card ≤ d := by
  refine le_trans (card_le_card ?_) ((G.card_neighborFinset_eq_degree x).trans_le (maxdeg x))
  exact fun y hy => (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2

variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {S : Finset V} {τ₁ τ w θ B : ℝ} {G : SimpleGraph Z} [DecidableRel G.Adj]
    {X : Finset Z} {parts : Finset (Finset Z)} {j : Z ↪ V}
    {D : System C S n (τ₁ / d) τ} (h : D.Link G X parts j w θ B)

theorem Link.test_size (i : Bool × Z) :
    tests C n j X G (constraint G d θ X parts) i ⊆ (D.menu h).real ∧
      ((tests C n j X G (constraint G d θ X parts) i).card : ℝ) ≤ d := by
  constructor
  · intro v hv
    obtain ⟨x, hit, rfl⟩ := mem_map.mp hv
    exact mem_map.mpr ⟨j x, h.incl x (mem_filter.mp hit).1, rfl⟩
  · unfold tests
    rw [card_map]
    apply Nat.cast_le.mpr
    have all (L : SimpleGraph Z) (e : L = G ∨ L = constraint G d θ X parts) :
        ∀ x, L.degree x ≤ d := by
      intro x
      rcases e with rfl | rfl
      · convert (h.contacts.regular x).le using 1
        congr 1
        exact Subsingleton.elim _ _
      · exact (h.contacts.neighbors (lt_of_lt_of_le (by decide) h.big) h.ht h.pos h.tiny x).2
    exact small_set _ (all _ (by split <;> simp)) X i.2

omit [Fintype C] in
include h in
theorem Link.test_load (v : Site V C n) :
    (readers univ (tests C n j X G (constraint G d θ X parts)) v).card ≤ 2 * d := by
  let J := constraint G d θ X parts
  let f := j.trans (embed V C (Route V n))
  by_cases hit : ∃ x, f x = v
  · obtain ⟨x, rfl⟩ := hit
    let a := (G.neighborFinset x).image (Prod.mk true)
    let b := (J.neighborFinset x).image (Prod.mk false)
    have small : a.card + b.card ≤ d + d :=
      Nat.add_le_add (card_image_le.trans ((G.card_neighborFinset_eq_degree x).trans_le
        (h.contacts.regular x).le)) (card_image_le.trans ((J.card_neighborFinset_eq_degree x).trans_le
          (h.contacts.neighbors (lt_of_lt_of_le (by decide) h.big) h.ht h.pos h.tiny x).2))
    refine le_trans (card_le_card ?_) ((card_union_le a b).trans (small.trans_eq (two_mul _).symm))
    rintro ⟨u,y⟩ hy
    obtain ⟨z, hz, eq⟩ := mem_map.mp (mem_filter.mp hy).2
    have same := f.injective eq
    subst z
    have edge := (mem_filter.mp hz).2
    cases u
    · exact mem_union_right _ (mem_image.mpr ⟨y, (J.mem_neighborFinset _ _).mpr
        (SimpleGraph.Adj.symm (show J.Adj y x from edge)), rfl⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨y, (G.mem_neighborFinset _ _).mpr
        (SimpleGraph.Adj.symm (show G.Adj y x from edge)), rfl⟩)
  · apply le_trans (Nat.le_of_eq (card_eq_zero.mpr ?_)) (Nat.zero_le _)
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨x, _, eq⟩ := mem_map.mp (mem_filter.mp hi).2
    exact hit ⟨x, eq⟩

end
end TotalColoring.Oriented.System

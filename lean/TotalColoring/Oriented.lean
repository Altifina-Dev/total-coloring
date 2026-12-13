import TotalColoring.Closed

/-! Order the two real endpoints and keep the path starting from the
smaller one. Paths to the reservoir keep their original orientation and
each gets its own private leaf. The row identity only uses symmetry of
the total weight between each pair of real vertices. -/

namespace TotalColoring.Oriented

open Finset Selection

noncomputable section

abbrev Path (V C I : Type) := C × V × V × I
abbrev Node (V C I : Type) := V ⊕ Path V C I

variable {V C I : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

def embed (V C I : Type) : V ↪ Node V C I := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩

def first (p : Path V C I) : Node V C I := .inl p.2.1

def last (S : Finset V) (p : Path V C I) : Node V C I :=
  if p.2.2.1 ∈ S then .inl p.2.2.1 else .inr p

def incidence (S : Finset V) (N : Node V C I → Finset (Node V C I)) :
    Incidence (Path V C I) (Node V C I) C where
  ends p := {first p, last S p}
  pair p := (card_insert_le _ _).trans (by simp)
  colour p := p.1
  closed := N

variable [Fintype V] [Fintype C] [Fintype I] (S : Finset V)
    (N : Node V C I → Finset (Node V C I)) (F : C → V → V → I → ℝ)

def rank (x : V) := Fintype.equivFin V x

def keep (S : Finset V) (x y : V) : Prop := x ∈ S ∧ (y ∈ S → rank x ≤ rank y)

open scoped Classical in
def full (p : Path V C I) : ℝ :=
  if keep S p.2.1 p.2.2.1 then F p.1 p.2.1 p.2.2.1 p.2.2.2 else 0

def mass (c : C) (x y : V) := ∑ i, F c x y i

theorem mem_row (u : Node V C I) (c : C) (p : Path V C I) :
    p ∈ (incidence S N).row u c ↔ (u = first p ∨ u = last S p) ∧ p.1 = c := by
  simp only [Incidence.row, Incidence.family, Incidence.incident, mem_inter,
    mem_filter, mem_univ, true_and, incidence, mem_insert, mem_singleton]
  exact and_congr_right fun _ => ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

omit [Fintype C] [Fintype I] in
open scoped Classical in
theorem split_weight (u : V) (hu : u ∈ S) (c : C) (x y : V) (i : I) :
    (if Sum.inl u ∈ (incidence S N).ends (c, x, y, i) then
      full S F (c, x, y, i) else 0) =
    (if x = u then if keep S u y then F c u y i else 0 else 0) +
    (if y = u then if x ∈ S ∧ rank x < rank u then F c x u i else 0 else 0) := by
  by_cases a : x = u
  · subst x
    by_cases b : y = u
    · subst y
      simp [incidence, first, full, keep, hu]
    · simp [incidence, first, full, b]
  · by_cases b : y = u
    · subst y
      have ne : rank x ≠ rank u := fun h => a ((Fintype.equivFin V).injective h)
      simp [incidence, first, last, full, keep, hu, a, Ne.symm a, le_iff_lt_or_eq, ne]
    · by_cases hy : y ∈ S <;> simp [incidence, first, last, a, b, Ne.symm a, Ne.symm b, hy]

open scoped Classical in
theorem real_row (sym : ∀ c, ∀ x ∈ S, ∀ y ∈ S, mass F c x y = mass F c y x)
    (u : V) (hu : u ∈ S) (c : C) :
    ∑ p ∈ (incidence S N).row (.inl u) c, full S F p = ∑ y, mass F c u y := by
  have eq : (incidence S N).row (.inl u) c =
      univ.filter (fun p => p.1 = c ∧ Sum.inl u ∈ (incidence S N).ends p) := by
    ext p
    rw [mem_row, mem_filter, and_comm, and_iff_right (mem_univ p)]
    simp [incidence]
  rw [eq, sum_filter]
  simp only [Fintype.sum_prod_type, ite_and]
  rw [show (∑ z : C, ∑ x : V, ∑ y : V, ∑ i : I,
      if z = c then (if Sum.inl u ∈ (incidence S N).ends (z, x, y, i) then
        full S F (z, x, y, i) else 0) else 0) =
    ∑ x : V, ∑ y : V, ∑ i : I, if Sum.inl u ∈ (incidence S N).ends (c, x, y, i) then
        full S F (c, x, y, i) else 0 by
      rw [sum_eq_single c]
      · simp
      · intro z _ h
        simp [h]
      · simp]
  simp only [split_weight S N F u hu c, sum_add_distrib, ← ite_sum_zero]
  simp only [sum_ite_eq', mem_univ, ite_true]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ S
  · rcases lt_or_ge (rank y) (rank u) with h | h
    · simp [keep, hu, hy, h, not_le_of_gt h]
      exact sym c y hy u hu
    · simp [keep, hu, hy, h, not_lt_of_ge h, mass]
  · simp [keep, hu, hy, mass]

end

end TotalColoring.Oriented

import TotalColoring.SplitParity
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Section 3. Hall's theorem assigns each edge to one endpoint, with
half the incidences assigned at each vertex. Taking the edges assigned
to the left side then halves the degree on both sides. Distinct edge
labels may have the same endpoints. -/

namespace TotalColoring.Split

open Finset
open scoped Classical

variable {E W : Type}

def incidence (l r : E → W) (x : W) (e : E) := l e = x ∨ r e = x

theorem incidence_ends (l r : E → W) (apart : ∀ e f, l e ≠ r f) (e : E) :
    Ends (incidence l r) e (l e) (r e) :=
  ⟨apart e e, fun _ => or_congr eq_comm eq_comm⟩

section Assignment

variable (R : W → E → Prop) (A : Finset E)

private abbrev Place := Σ x : W, Fin (deg R A x / 2)

private noncomputable def places (X : Finset W) : Finset (Place R A) :=
  X.sigma fun x => (univ : Finset (Fin (deg R A x / 2)))

private theorem twice_places (even : EvenSet R A) (X : Finset W) :
    2 * (places R A X).card = ∑ x ∈ X, deg R A x := by
  rw [places, card_sigma, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [card_univ, Fintype.card_fin]
  exact Nat.mul_div_cancel' (even x).two_dvd

variable [Fintype W] [DecidableEq W] [DecidableEq E]

private theorem assign_places (even : EvenSet R A)
    (two : ∀ e ∈ A, (univ.filter fun x => R x e).card = 2) :
    ∃ f : Place R A → E, Function.Injective f ∧ (∀ t, R t.1 (f t)) ∧ univ.image f = A := by
  let row (t : Place R A) := A.filter (R t.1)
  have hall (T : Finset (Place R A)) : T.card ≤ (T.biUnion row).card := by
    let X := T.image Sigma.fst
    let U := T.biUnion row
    have le : T ⊆ places R A X := fun t ht =>
      mem_sigma.mpr ⟨mem_image_of_mem Sigma.fst ht, mem_univ _⟩
    have bound : 2 * (places R A X).card ≤ 2 * U.card := by
      calc
        _ = ∑ x ∈ X, deg R A x := twice_places R A even X
        _ ≤ ∑ x ∈ X, deg R U x := by
          refine sum_le_sum fun x hx => card_le_card ?_
          obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
          exact fun e he => mem_filter.mpr ⟨mem_biUnion.mpr ⟨t, ht, he⟩, (mem_filter.mp he).2⟩
        _ = ∑ e ∈ U, (X.filter fun x => R x e).card := by
          simp only [deg, card_filter]
          rw [sum_comm]
        _ ≤ ∑ _e ∈ U, 2 := by
          refine sum_le_sum fun e he => ?_
          obtain ⟨t, _, ht⟩ := mem_biUnion.mp he
          rw [← two e (mem_filter.mp ht).1]
          exact card_le_card (filter_subset_filter _ (subset_univ _))
        _ = 2 * U.card := by rw [sum_const, smul_eq_mul, mul_comm]
    exact (card_le_card le).trans (Nat.le_of_mul_le_mul_left bound (by decide))
  obtain ⟨f, inj, inc⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  refine ⟨f, inj, fun t => (mem_filter.mp (inc t)).2, eq_of_subset_of_card_le ?_ ?_⟩
  · intro e he
    obtain ⟨t, _, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp (inc t)).1
  · have total : 2 * (places R A univ).card = 2 * A.card := by
      calc
        _ = ∑ x, deg R A x := twice_places R A even _
        _ = ∑ e ∈ A, (univ.filter fun x => R x e).card := by
          simp only [deg, card_filter]
          rw [sum_comm]
        _ = ∑ _e ∈ A, 2 := sum_congr rfl two
        _ = 2 * A.card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [places, univ_sigma_univ] at total
    rw [card_image_of_injective _ inj]
    exact Nat.le_of_mul_le_mul_left total.ge (by decide)

end Assignment

variable [Fintype W] [DecidableEq W] [DecidableEq E]

theorem split_even (l r : E → W) (apart : ∀ e f, l e ≠ r f) (A : Finset E)
    (even : EvenSet (incidence l r) A) :
    ∃ U ⊆ A, ∀ x, 2 * deg (incidence l r) U x = deg (incidence l r) A x := by
  let R := incidence l r
  have two (e : E) (_ : e ∈ A) : (univ.filter fun x => R x e).card = 2 := by
    have eq : (univ.filter fun x => R x e) = {l e, r e} := by
      ext x
      rw [mem_filter, mem_insert, mem_singleton, and_iff_right (mem_univ _)]
      exact (incidence_ends l r apart e).2 x
    rw [eq, card_insert_of_notMem (by simpa using apart e e), card_singleton]
  obtain ⟨f, inj, inc, span⟩ := assign_places R A even two
  let left (x : W) := ∃ e, l e = x
  let P (t : Place R A) := left t.1
  let U := (univ.filter P).image f
  refine ⟨U, ?_, ?_⟩
  · rw [← span]
    exact image_mono f (filter_subset _ _)
  intro x
  let B := univ.filter fun t => R x (f t)
  let F := univ.filter fun t : Place R A => t.1 = x
  have total : deg R A x = B.card := by
    unfold deg
    conv => lhs; rw [← span, filter_image, card_image_of_injective _ inj]
  have half : 2 * F.card = deg R A x := by
    have eq : F = places R A {x} := by ext t; simp [F, places]
    rw [eq, twice_places R A even, sum_singleton]
  have selected : deg R U x = (B.filter P).card := by
    rw [deg, show U = (univ.filter P).image f from rfl, filter_image,
      card_image_of_injective _ inj]
    exact congrArg card (by ext t; simp only [B, mem_filter]; tauto)
  have at_left {e y} (h : R y e) (hy : left y) : l e = y := by
    obtain ⟨a, ha⟩ := hy
    exact h.resolve_right fun he => apart a e (ha.trans he.symm)
  have at_right {e y} (h : R y e) (hy : ¬left y) : r e = y :=
    h.resolve_left fun he => hy ⟨e, he⟩
  have fiber (t : Place R A) (eq : t.1 = x) : t ∈ B :=
    mem_filter.mpr ⟨mem_univ _, eq ▸ inc t⟩
  change 2 * deg R U x = deg R A x
  rw [selected]
  by_cases side : left x
  · have eq : B.filter P = F := by
      ext t
      simp only [F, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨ht, hp⟩
        exact (at_left (inc t) hp).symm.trans (at_left (mem_filter.mp ht).2 side)
      · intro h
        exact ⟨fiber t h, show left t.1 from h.symm ▸ side⟩
    exact eq.symm ▸ half
  · have eq : (B.filter fun t => ¬P t) = F := by
      ext t
      simp only [F, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨ht, hp⟩
        exact (at_right (inc t) hp).symm.trans (at_right (mem_filter.mp ht).2 side)
      · intro h
        exact ⟨fiber t h, show ¬left t.1 from h.symm ▸ side⟩
    have count := card_filter_add_card_filter_not (s := B) P
    rw [eq] at count
    omega

end TotalColoring.Split

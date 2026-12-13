import TotalColoring.SplitEdges
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Section 3. Assign half the incidences at each vertex to distinct
edges by Hall's theorem. Each assigned vertex is the tail of its edge.
The degree sum guarantees that every edge receives a tail. -/

namespace TotalColoring.Split

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem incidence_bound (X : Finset V) (U : Finset (Sym2 V))
    (cover : ∀ x ∈ X, G.incidenceFinset x ⊆ U) :
    ∑ x ∈ X, G.degree x ≤ 2 * U.card := by
  calc
    _ ≤ ∑ x ∈ X, ∑ e ∈ U, if x ∈ e then 1 else 0 := by
      refine sum_le_sum fun x hx => ?_
      rw [← card_filter, ← card_incidenceFinset_eq_degree]
      exact card_le_card fun e he => mem_filter.mpr
        ⟨cover x hx he, (mem_incidenceFinset.mp he).2⟩
    _ = ∑ e ∈ U, ∑ x ∈ X, if x ∈ e then 1 else 0 := sum_comm
    _ ≤ ∑ _e ∈ U, 2 := by
      refine sum_le_sum fun e _ => ?_
      obtain ⟨a, b⟩ := e
      rw [← card_filter]
      refine le_trans (card_le_card ?_) (card_le_two (a := a) (b := b))
      intro x hx
      rw [mem_insert, mem_singleton]
      exact Sym2.mem_iff.mp (mem_filter.mp hx).2
    _ = 2 * U.card := by rw [sum_const, smul_eq_mul, mul_comm]

private abbrev Token := Σ x : V, Fin (G.degree x / 2)

private def tokens (X : Finset V) : Finset (Token G) :=
  X.sigma fun x => (univ : Finset (Fin (G.degree x / 2)))

omit [DecidableEq V] in
private theorem twice_tokens (even : ∀ x, Even (G.degree x)) (X : Finset V) :
    2 * (tokens G X).card = ∑ x ∈ X, G.degree x := by
  rw [tokens, card_sigma, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [card_univ, Fintype.card_fin]
  exact Nat.mul_div_cancel' (even x).two_dvd

private theorem assign (even : ∀ x, Even (G.degree x)) :
    ∃ f : Token G → Sym2 V, Function.Injective f ∧
      (∀ t, t.1 ∈ f t) ∧ univ.image f = G.edgeFinset := by
  let row (t : Token G) := G.incidenceFinset t.1
  have hall (T : Finset (Token G)) : T.card ≤ (T.biUnion row).card := by
    let X := T.image Sigma.fst
    have le : T ⊆ tokens G X := fun t ht =>
      mem_sigma.mpr ⟨mem_image_of_mem Sigma.fst ht, mem_univ _⟩
    have cover (x : V) (hx : x ∈ X) : G.incidenceFinset x ⊆ T.biUnion row := by
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
      exact fun _ he => mem_biUnion.mpr ⟨t, ht, he⟩
    have bound := incidence_bound G X _ cover
    rw [← twice_tokens G even] at bound
    exact (card_le_card le).trans (Nat.le_of_mul_le_mul_left bound (by decide))
  obtain ⟨f, inj, inc⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  refine ⟨f, inj, fun t => (mem_incidenceFinset.mp (inc t)).2, eq_of_subset_of_card_le ?_ ?_⟩
  · intro e he
    obtain ⟨t, _, rfl⟩ := mem_image.mp he
    exact G.incidenceFinset_subset _ (inc t)
  · have total := twice_tokens G even univ
    rw [tokens, univ_sigma_univ, sum_degrees_eq_twice_card_edges] at total
    rw [card_image_of_injective _ inj]
    exact Nat.le_of_mul_le_mul_left total.ge (by decide)

theorem orient (even : ∀ x, Even (G.degree x)) : ∃ E, Orients G E := by
  obtain ⟨f, inj, inc, span⟩ := assign G even
  let head (t : Token G) := (Sym2.mem_iff_exists.mp (inc t)).choose
  let arc (t : Token G) := (t.1, head t)
  let edge (p : V × V) := s(p.1, p.2)
  have read (t : Token G) : f t = edge (arc t) :=
    (Sym2.mem_iff_exists.mp (inc t)).choose_spec
  have inject : Function.Injective arc := by
    intro t u h
    apply inj
    rw [read, read, h]
  let E := univ.image arc
  have listed (x y : V) (h : (x, y) ∈ E) : G.Adj x y := by
    obtain ⟨t, _, ht⟩ := mem_image.mp h
    rw [← G.mem_edgeSet, ← mem_edgeFinset, ← span]
    exact mem_image.mpr ⟨t, mem_univ _, (read t).trans (congrArg edge ht)⟩
  have edges (x y : V) : G.Adj x y ↔ (x, y) ∈ E ∨ (y, x) ∈ E := by
    constructor
    · intro adj
      rw [← G.mem_edgeSet, ← mem_edgeFinset, ← span] at adj
      obtain ⟨t, ht, eq⟩ := mem_image.mp adj
      have pair : s((arc t).1, (arc t).2) = s(x, y) := (read t).symm.trans eq
      rcases Sym2.eq_iff.mp pair with h | h
      · exact .inl (mem_image.mpr ⟨t, ht, Prod.ext h.1 h.2⟩)
      · exact .inr (mem_image.mpr ⟨t, ht, Prod.ext h.1 h.2⟩)
    · exact fun h => h.elim (listed x y) (fun k => (listed y x k).symm)
  have unique : ∀ {x y}, (x, y) ∈ E → (y, x) ∉ E := by
    intro x y h k
    obtain ⟨t, _, ht⟩ := mem_image.mp h
    obtain ⟨u, _, hu⟩ := mem_image.mp k
    have eq : t = u := by
      apply inj
      rw [read, read, ht, hu]
      exact Sym2.eq_swap
    exact (listed x y h).ne (congrArg Prod.fst (ht.symm.trans ((congrArg arc eq).trans hu)))
  refine ⟨E, edges, unique, ?_⟩
  intro x
  have fiber : (univ.filter fun t : Token G => (arc t).1 = x) = tokens G {x} := by
    ext t
    simp [tokens, arc]
  have count : 2 * (outgoing E x).card = G.degree x := by
    rw [outgoing, show E = univ.image arc from rfl, filter_image, fiber,
      card_image_of_injective _ inject, twice_tokens G even, sum_singleton]
  have both := degrees_of_edges edges unique x
  omega

end TotalColoring.Split

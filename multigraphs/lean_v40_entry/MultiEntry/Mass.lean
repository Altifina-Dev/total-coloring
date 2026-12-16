import MultiFactors.Names

/-! Internal edge counts on a union of cells and a set of ordinary vertices. -/

namespace MultiTotal.Entry

open Finset Division Distribution Factor TotalColoring.Split
open scoped Classical

variable {V E J : Type} {G : Graph V E} {p : ℕ}
    [Fintype V] [DecidableEq V]

theorem union_links (P : Plan G J p) (A : Finset E) (real : ∀ e ∈ A, P.realEdge e)
    (I : Finset J) {x : V} (hx : x ∈ P.X ∨ x ∈ P.W) :
    links G A x (univ.filter fun y => ∃ i ∈ I, P.cell y = some i) =
      ∑ i ∈ I, (P.count A (.into x i):ℝ) := by
  let f (i : J) := (G.star A x).filter fun e => P.cell (G.other x e) = some i
  have dis : (I : Set J).PairwiseDisjoint f := by
    intro i _ j _ ij
    apply disjoint_left.mpr
    intro e hi hj
    exact ij (Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  rw [links_star]
  apply Eq.trans (b := ((I.biUnion f).card:ℝ))
  · apply congrArg (fun B : Finset E => (B.card:ℝ))
    ext e
    simp only [f,mem_filter,mem_biUnion,mem_univ,true_and]
    grind
  rw [card_biUnion dis,Nat.cast_sum]
  refine sum_congr rfl fun i _ => congrArg Nat.cast ?_
  have eq := Frame.into (P := P) A i hx
  rw [filter_eq_self.mpr real] at eq
  exact eq

theorem union_mass [Fintype E] [DecidableEq E] (P : Plan G J p) (A : Finset E)
    (real : ∀ e ∈ A, P.realEdge e) (I : Finset J) (Y : Finset V) (sub : Y ⊆ P.X) :
    let U := univ.filter (fun x => ∃ i ∈ I, P.cell x = some i)
    2 * mass A (inSet G (U ∪ Y)) = 2 * mass A (inSet G Y) +
      2 * (∑ x ∈ Y, ∑ i ∈ I, (P.count A (.into x i):ℝ)) +
      (∑ x ∈ U, ((G.star A x).card:ℝ)) - P.wall A I := by
  intro U
  have dis : Disjoint U Y := by
    apply disjoint_left.mpr
    intro x hU hY
    obtain ⟨i,_,hi⟩ := (mem_filter.mp hU).2
    rw [(P.cells x).mpr (sub hY)] at hi
    cases hi
  have wall : P.wall A I = cut G A U := by
    rw [P.wall_boundary,filter_eq_self.mpr real]
    rfl
  have link : (∑ x ∈ Y, links G A x U) = ∑ x ∈ Y, ∑ i ∈ I, (P.count A (.into x i):ℝ) :=
    sum_congr rfl fun _ hx => union_links P A real I (.inl (sub hx))
  have eq := cut_union G A dis
  rw [cut_eq G A (U ∪ Y),links_inner G A (U ∪ Y),sum_union dis,link] at eq
  rw [mass_card,mass_card,wall]
  unfold inner at eq
  linarith only [eq]

end MultiTotal.Entry

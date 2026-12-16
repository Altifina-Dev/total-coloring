import MultiFactors.Frame

/-! Identify the edge tests of the division with the counts used
in the matching distribution. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer Factor
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    {F : Finset E} {k : ℕ}

omit [Fintype V] [DecidableEq E] in
private theorem endpoints (x : V) (e : E) (q : V → Prop) :
    (G.Inc x e ∧ q (G.other x e)) ↔
      (G.a e = x ∧ q (G.b e)) ∨ (G.b e = x ∧ q (G.a e)) := by
  by_cases a : G.a e = x
  · have b : G.b e ≠ x := fun b => G.ne e (a.trans b.symm)
    simp [Graph.Inc,Graph.other,a,b]
  · simp [Graph.Inc,Graph.other,a]

theorem home_count (i : J) {x : V} (hx : x ∈ assigned P i) :
    ((T.cells F k).home x).card = P.count F (.group x i) := by
  obtain ⟨hw,hi⟩ := mem_filter.mp hx
  apply congrArg Finset.card
  ext e
  change e ∈ ((G.star (F.filter P.realEdge) x).filter fun f =>
    G.other x f ∉ P.X ∧ G.other x f ∉ P.W ∧ P.cell (G.other x f) = P.cell x) ↔ _
  have ep := endpoints (G := G) x e (fun y => y ∉ P.X ∧ y ∉ P.W ∧ P.cell y = some i)
  simp only [mem_filter,Graph.mem_star,cellMatch,CellTest.forward,hi]
  grind

omit [Fintype V] [DecidableEq E] in
theorem into (A : Finset E) (i : J) {x : V} (hx : x ∈ P.X ∨ x ∈ P.W) :
    ((G.star (A.filter P.realEdge) x).filter fun e =>
      P.cell (G.other x e) = some i).card = P.count A (.into x i) := by
  apply congrArg Finset.card
  ext e
  have ep := endpoints (G := G) x e (fun y => P.cell y = some i)
  simp only [mem_filter,Graph.mem_star,cellMatch,CellTest.forward]
  grind

theorem links_sum (A : Finset E) (I : Finset J) {x : V} (hx : x ∈ P.X ∨ x ∈ P.W) :
    links G (A.filter P.realEdge) x ((T.cells F k).U I) =
    ∑ i ∈ I, (P.count A (.into x i):ℝ) := by
  let f (i : J) := (G.star (A.filter P.realEdge) x).filter fun e =>
    P.cell (G.other x e) = some i
  have dis : (I : Set J).PairwiseDisjoint f := by
    intro i _ j _ ij
    apply Finset.disjoint_left.mpr
    intro e hi hj
    exact ij (Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  rw [links_star]
  apply Eq.trans (b := ((I.biUnion f).card:ℝ))
  · apply congrArg (fun A : Finset E => (A.card:ℝ))
    ext e
    simp only [mem_filter,T.mem_U,mem_biUnion,f]
    grind
  rw [card_biUnion dis,Nat.cast_sum]
  exact sum_congr rfl fun i _ => congrArg Nat.cast (into A i hx)

omit [DecidableEq E] in
theorem signed_eq (A : Finset E) (i : J) :
    P.signed A i =
      (∑ x ∈ part P i true, ((G.star A x).card:ℝ)) -
      ∑ x ∈ part P i false, ((G.star A x).card:ℝ) := by
  unfold Plan.signed part
  rw [sum_filter,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases P.side x <;> simp
  split <;> simp

end
end MultiTotal.Division.Frame

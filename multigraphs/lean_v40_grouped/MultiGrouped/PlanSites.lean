import MultiFactors.Frame
import MultiFactors.Home

/-!
Grouping assigns indices only to the representatives. The plan will
extend these indices to the high exterior vertices. For the choice
of a home we count the actual edge names into each shore.
-/

namespace MultiTotal.Division

open Finset Distribution
open scoped Classical
noncomputable section

structure Sites (V J : Type) where
  ix : V → Option J
  side : V → Bool
  exterior : Finset V
  out : ∀ x ∈ exterior, ix x = none

namespace Sites

variable {V E J : Type} {p : ℕ} (S : Sites V J) (G : Graph V E)
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

structure Planned (S : Sites V J) (G : Graph V E) (lab : V → E → Fin p → Bool)
    (D μ : ℕ) (P : Plan G J p) : Prop where
  regular : P.X ∪ P.W = univ.filter (fun x => S.ix x = none)
  outer : P.W ⊆ S.exterior
  part : ∀ i b, Frame.part P i b = univ.filter (fun x => S.ix x = some i ∧ S.side x = b)
  cell : ∀ x, x ∉ P.W → P.cell x = S.ix x
  side : ∀ x, x ∉ P.W → P.side x = S.side x
  labels : P.lab = lab
  real : ∀ e, P.realEdge e
  light : ∀ I : Finset J, I.card ≤ 4*μ → ∀ x ∈ P.X, x ∈ S.exterior →
    links G univ x (I.biUnion fun i => univ.filter (fun y => S.ix y = some i)) ≤ 0.75*D
  heavy : ∀ x ∈ P.W, 0.75 ≤ (P.count univ (.reps x):ℝ)/D
  home : ∀ i, ∀ x ∈ Frame.assigned P i, 3*(D:ℝ) ≤ 16*(μ:ℝ)*P.count univ (.group x i)
  saved : ∀ x ∈ P.W, 3/(32*(μ:ℝ)) ≤ ((P.bag univ x).card:ℝ)/D

def toward (x : V) (i : J) :=
  (G.star univ x).filter fun e => S.ix (G.other x e) = some i

def loads (x : V) (i : J) (b : Bool) :=
  ((S.toward G x i).filter fun e => S.side (G.other x e) = b).card

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem toward_card (x : V) (i : J) :
    ((S.toward G x i).card:ℝ) = (S.loads G x i true:ℝ) + S.loads G x i false := by
  let pred (e : E) := S.side (G.other x e) = true
  have eq := card_filter_add_card_filter_not (s := S.toward G x i) pred
  simpa [loads, pred, Nat.cast_add] using (congrArg (Nat.cast (R := ℝ)) eq.symm)

theorem links_groups (x : V) (I : Finset J) :
    links G univ x (I.biUnion fun i => univ.filter (fun y => S.ix y = some i)) =
      ∑ i ∈ I, ((S.loads G x i true:ℝ) + S.loads G x i false) := by
  have dis : (I : Set J).PairwiseDisjoint (S.toward G x) := by
    intro i _ j _ ne
    refine disjoint_left.mpr fun e hi hj => ne ?_
    exact Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  rw [links_star]
  apply Eq.trans (b := ((I.biUnion (S.toward G x)).card:ℝ))
  · apply congrArg (fun A : Finset E => (A.card:ℝ))
    ext e
    simp only [toward, mem_filter, mem_biUnion, mem_univ, true_and]
    grind
  rw [card_biUnion dis, Nat.cast_sum]
  exact sum_congr rfl fun i _ => S.toward_card G x i

end Sites
end
end MultiTotal.Division

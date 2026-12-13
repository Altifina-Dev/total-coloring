import TotalColoring.RoundLayers

/-! Pair the entries of each dyadic list and stack the two sides.
Disjoint ambient graphs force all occurrences of an edge to come
from a single list, with at most one occurrence per pair index. -/

namespace TotalColoring.Round

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {C V : Type} {m : ℕ}

def tally [Fintype C] (M : C → Fin (2 ^ m) → SimpleGraph V) (w : SimpleGraph V → ℝ) :=
  ∑ c, ∑ i, w (M c i)

private def pairIndex (m : ℕ) : Bool × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
  Fintype.equivOfCardEq (by simp [pow_succ'])

variable (M : C → Fin (2 ^ (m + 1)) → SimpleGraph V)

def side (b : Bool) (x : C × Fin (2 ^ m)) := M x.1 (pairIndex m (b, x.2))

theorem side_mem (b : Bool) (x : C × Fin (2 ^ m)) : ∃ i, side M b x = M x.1 i :=
  ⟨pairIndex m (b, x.2), rfl⟩

theorem side_le (F : C → SimpleGraph V) (sub : ∀ c i, M c i ≤ F c)
    (b : Bool) (x : C × Fin (2 ^ m)) : side M b x ≤ F x.1 :=
  sub x.1 (pairIndex m (b, x.2))

variable [Fintype C]

theorem tally_sides (w : SimpleGraph V → ℝ) :
    tally M w = (∑ i, w (side M true i)) + ∑ i, w (side M false i) := by
  rw [tally, Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [← (pairIndex m).sum_comp (fun j => w (M c j)), Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem side_load (F : C → SimpleGraph V) (sub : ∀ c i, M c i ≤ F c)
    (sep : Pairwise fun i j => Disjoint (F i) (F j)) (x y : V) :
    load (stack (side M true)) (stack (side M false)) x y ≤ 2 ^ m := by
  let G := chain (stack (side M true)) (stack (side M false))
  have inside (i : C × Fin (2 ^ m)) (h : G.Adj (i, x) (i, y)) : (F i.1).Adj x y := by
    rcases h with a | b
    · exact side_le M F sub true i a.2
    · exact side_le M F sub false i b.2
  unfold load
  refine le_trans (card_le_card_of_injOn Prod.snd (t := (univ : Finset (Fin (2 ^ m))))
    (fun _ _ => mem_univ _) ?_) (by simp)
  intro i hi j hj eq
  apply Prod.ext _ eq
  by_contra ne
  exact SimpleGraph.disjoint_left.mp (sep ne) x y (inside i (mem_filter.mp hi).2)
    (inside j (mem_filter.mp hj).2)

end
end TotalColoring.Round

import MultiRecolor.OldChange

/-! Compare the final discrepancies directly with the original
matchings, paying for the transfer and the selected paths once each. -/

namespace MultiTotal.Walk

open Finset TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype C] [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U Y W : C → Finset E} {S : Finset V} {A B : I → Finset V}
    {n d : ℕ} {u κ g δ : ℝ} {x : Index (misses G U S) → Pick V n}

theorem Swaps.pack_total (swaps : Swaps G R F U S A B u x Y d κ g)
    (per : ∀ i c, |discrepancy G (W c) (A i) (B i) - discrepancy G (Y c) (A i) (B i)| ≤
      (⌈width (A i) (B i) / d⌉₊ : ℝ))
    (all : ∀ i, (∑ c, |discrepancy G (W c) (A i) (B i) - discrepancy G (Y c) (A i) (B i)|) <
      4*δ*width (A i) (B i)) :
    (∀ i c, |discrepancy G (W c) (A i) (B i) - discrepancy G (U c) (A i) (B i)| ≤
      (11+2*g)*⌈width (A i) (B i) / d⌉₊) ∧
    ∀ i, (∑ c, |discrepancy G (W c) (A i) (B i) - discrepancy G (U c) (A i) (B i)|) <
      (κ+4*δ)*width (A i) (B i) := by
  constructor
  · intro i c
    refine (abs_sub_le _ (discrepancy G (Y c) (A i) (B i)) _).trans ?_
    exact (add_le_add (per i c) (swaps.perColor i c)).trans_eq (by ring)
  · intro i
    refine lt_of_le_of_lt (sum_le_sum (fun c _ =>
      abs_sub_le _ (discrepancy G (Y c) (A i) (B i)) _)) ?_
    rw [sum_add_distrib]
    exact (add_lt_add_of_lt_of_le (all i) (swaps.total i)).trans_eq (by ring)

end
end MultiTotal.Walk

import MultiRecolor.OldTotal
import MultiRecolor.Result

/-! The three bounds on the early discrepancies at the start of Section 11. -/

namespace MultiTotal.Walk

open Finset TotalColoring.Flow
open scoped Classical
noncomputable section

def Before {C : Type} [Fintype C] (f : C → ℝ) (d : ℕ) (η : ℝ) : Prop :=
  (∀ c, |f c| ≤ 2) ∧ (∑ c, |f c|) ≤ Fintype.card C ∧
  |∑ c, f c| ≤ 20*η*d + 2*(d:ℝ)^((9:ℝ)/10)

structure After {C : Type} [Fintype C] (f : C → ℝ) (d : ℕ) (η m κ δ g : ℝ) : Prop where
  bound : ∀ c, |f c| ≤ 2 + (11+2*g)*⌈m / d⌉₊
  total : (∑ c, |f c|) ≤ Fintype.card C + (κ+4*δ)*m
  imbalance : |∑ c, f c| ≤ (κ+4*δ)*m + 20*η*d + 2*(d:ℝ)^((9:ℝ)/10)

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype C] [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U Y W : C → Finset E} {S : Finset V} {A B : I → Finset V}
    {n d : ℕ} {u κ g δ η : ℝ} {x : Index (misses G U S) → Pick V n}

theorem Before.change {f f' : C → ℝ} {m : ℝ} (h : Before f d η)
    (individual : ∀ c, |f' c - f c| ≤ (11+2*g)*⌈m / d⌉₊)
    (total : (∑ c, |f' c - f c|) < (κ+4*δ)*m) :
    After f' d η m κ δ g := by
  have cost (c) := abs_sub_le (f' c) (f c) 0
  simp only [sub_zero] at cost
  constructor
  · intro c
    rw [add_comm]
    exact (cost c).trans (add_le_add (individual c) (h.1 c))
  · refine (sum_le_sum (fun c _ => cost c)).trans ?_
    rw [sum_add_distrib, add_comm]
    exact add_le_add h.2.1 total.le
  · have dif := (abs_sum_le_sum_abs (fun c => f' c - f c) univ).trans total.le
    rw [sum_sub_distrib] at dif
    have up := abs_sub_le (∑ c, f' c) (∑ c, f c) 0
    simp only [sub_zero] at up
    exact up.trans ((add_le_add dif h.2.2).trans_eq (add_assoc _ _ _).symm)

theorem Swaps.after (swaps : Swaps G R F U S A B u x Y d κ g)
    (per : ∀ i c, |discrepancy G (W c) (A i) (B i) - discrepancy G (Y c) (A i) (B i)| ≤
      (⌈width (A i) (B i) / d⌉₊ : ℝ))
    (all : ∀ i, (∑ c, |discrepancy G (W c) (A i) (B i) - discrepancy G (Y c) (A i) (B i)|) <
      4*δ*width (A i) (B i))
    (pre : ∀ i, Before (fun c => discrepancy G (U c) (A i) (B i)) d η) (i : I) :
    After (fun c => discrepancy G (W c) (A i) (B i)) d η (width (A i) (B i)) κ δ g := by
  obtain ⟨single,tot⟩ := swaps.pack_total per all
  exact (pre i).change (single i) (tot i)

end
end MultiTotal.Walk

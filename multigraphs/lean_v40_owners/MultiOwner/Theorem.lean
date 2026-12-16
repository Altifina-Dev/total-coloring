import MultiOwner.Columns
import MultiOwner.Table

/-! Lemma 12.1. The input describes a part after its vertex slots
have been chosen. The forbidden table, restriction and assignment
are all constructed from the boundary coloring. -/

namespace MultiTotal.Owners

open Finset
open scoped Classical
noncomputable section

variable {V E C X : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    (G : Graph V E) [DecidableRel G.underlying.Adj] {R : Finset E}
    (A : (G.spanning R).Painting C) {O : Finset V} (f : ↥O → C)
    (S : Finset V) (U : X → Finset V) (slots : X → C)
    {d : ℕ} {α g z l ρ ν : ℝ}

set_option maxHeartbeats 1400000 in
theorem lemma_12_1 (h : Limits α g z l ρ ν) (hd : 0 < d) (large : 80 ≤ l/8*d)
    (size : 0.48*d ≤ (Fintype.card X : ℝ))
    (inside : ∀ x, U x ⊆ S) (small : ∀ x, (U x).card ≤ 2)
    (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (cap : ∀ c, ((univ.filter fun y => slots y = c).card : ℝ) ≤ 3*g)
    (full : ∀ y ∈ O, ∀ e, G.Inc y e → e ∈ R)
    (degree : ∀ v ∈ S, ((G.star R v).card : ℝ) ≤ α*d)
    (mass : (Group.incidences G R S : ℝ) ≤ 100*z*d^2)
    (test : PartTest G A f S slots d z l ρ ν) :
    Restricted (allowed U (forbidden G A f) slots) d g z l := by
  refine restrict_table S U _ slots h (Nat.cast_pos.mpr hd) large size inside small apart cap ?_ ?_
    (column_room G A f S slots h size test)
  · intro v hv
    have le := (Nat.cast_le (α := ℝ)).mpr (forbidden_card G A f full v)
    rw [Nat.cast_mul,Nat.cast_ofNat] at le
    linarith only [le,degree v hv]
  · have le := (Nat.cast_le (α := ℝ)).mpr (forbidden_total G A f full S)
    rw [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] at le
    linarith only [le,mass]

end
end MultiTotal.Owners

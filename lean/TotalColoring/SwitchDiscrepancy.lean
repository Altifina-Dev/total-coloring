import TotalColoring.SwitchClasses

/-! Discrepancy on a bipartite core equals the number of free
vertices on the second side minus that on the first. -/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {n : ℕ} {T τ : ℝ} {D : System C S n T τ}
    {H : Transfers V C} {A : Classes G C} {K : Trial V C n → Prop}
    (F : D.Pack H K) (R : D.Realization H A)

def sign (U W : Finset V) (x : V) : ℝ :=
  (if x ∈ W then 1 else 0) - (if x ∈ U then 1 else 0)

omit [Fintype V] in
theorem sign_small (U W : Finset V) (x : V) : |sign U W x| ≤ 1 := by
  unfold sign
  split_ifs <;> norm_num

omit [Fintype V] in
theorem sign_outside (U W : Finset V) (x : V) (hx : x ∉ U ∪ W) : sign U W x = 0 := by
  simp only [mem_union, not_or] at hx
  simp [sign, hx.1, hx.2]

def Classes.count (A : Classes G C) (c : C) (U : Finset V) : ℝ :=
  (U.filter fun x => ¬A.free c x).card

def Classes.discrepancy (A : Classes G C) (U W : Finset V) (c : C) :=
  A.count c U - A.count c W - ((U.card : ℝ) - W.card)

omit [Fintype V] [DecidableEq V] in
theorem Classes.count_eq (A : Classes G C) (c : C) (U : Finset V) :
    A.count c U = (U.card : ℝ) - (U.filter (A.free c)).card := by
  rw [eq_sub_iff_add_eq, count, ← Nat.cast_add]
  exact_mod_cast (add_comm _ _).trans (card_filter_add_card_filter_not (s := U) (A.free c))

theorem Classes.signed (A : Classes G C) (c : C) (U W : Finset V) :
    A.discrepancy U W c = ∑ x, if A.free c x then sign U W x else 0 := by
  have side (Y : Finset V) :
      (∑ x, if A.free c x then (if x ∈ Y then (1 : ℝ) else 0) else 0) =
        ((Y.filter (A.free c)).card : ℝ) := by
    have eq : (univ.filter (A.free c)).filter (fun x => x ∈ Y) = Y.filter (A.free c) := by
      ext x
      simp [and_comm]
    rw [← sum_filter, ← sum_filter, eq, sum_const, nsmul_eq_mul, mul_one]
  rw [discrepancy, count_eq, count_eq, ← side, ← side]
  have dist (p : Prop) [Decidable p] (a b : ℝ) :
      (if p then a - b else 0) = (if p then a else 0) - (if p then b else 0) := by
    split <;> simp
  simp only [sign, dist, sum_sub_distrib]
  ring

end
end TotalColoring.Oriented.System

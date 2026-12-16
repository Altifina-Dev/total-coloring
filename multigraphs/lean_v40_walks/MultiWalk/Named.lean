import MultiWalk.Route
import MultiWalk.Label

/-! Split every actual reserve step according to its individual
edge name. The matching factor is independent of these labels. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] (G : Graph V E)
    {n : ℕ} {u : ℝ} {M K : Matrix V V ℝ}

abbrev Labels (E : Type) (r : PairRoute V n) := Fin (r.1.val + 1) → Option E

abbrev NamedRoute (V E : Type) (n : ℕ) := Σ r : PairRoute V n, Labels E r

def namedWeight (R : Finset E) (u : ℝ) (M K : Matrix V V ℝ)
    (x y : V) (r : PairRoute V n) (w : Labels E r) :=
  coefficient M x y r * ∏ i,
    namedStep G R u K (endpoints x r i).1 (endpoints x r i).2 (w i)

theorem namedWeight_sum (R : Finset E) (u : ℝ) (M K : Matrix V V ℝ)
    (x y : V) (r : PairRoute V n) :
    ∑ w, namedWeight G R u M K x y r w = pairWeight (actual G R u + K) M n x y r := by
  rw [route_product]
  unfold namedWeight
  rw [← mul_sum, ← Fintype.prod_sum (κ := fun _ => Option E) (fun i e =>
    namedStep G R u K (endpoints x r i).1 (endpoints x r i).2 e)]
  simp_rw [namedStep_sum]

variable [Fintype V] (R F : Finset E) (up : 0 < u) (hm : Kernel M) (kn : ∀ x y, 0 ≤ K x y)
include up hm kn

theorem namedWeight_nn (x y : V) (r : PairRoute V n) (w : Labels E r) :
    0 ≤ namedWeight G R u M K x y r w :=
  mul_nonneg (coefficient_nn hm _ _ _)
    (prod_nonneg fun _ _ => namedStep_nn G R up kn _ _ _)

theorem namedWeight_le (x y : V) (r : PairRoute V n) (w : Labels E r) :
    namedWeight G (R \ F) u M K x y r w ≤ namedWeight G R u M K x y r w :=
  mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => namedStep_nn G _ up kn _ _ _)
    (fun _ _ => namedStep_mono G up K sdiff_subset _ _ _)) (coefficient_nn hm x y r)

theorem namedWeight_valid {x y : V} {r : PairRoute V n} {w : Labels E r}
    (pos : 0 < namedWeight G (R \ F) u M K x y r w) (i : Fin (r.1.val + 1)) :
    match w i with
    | none => 0 < K (endpoints x r i).1 (endpoints x r i).2
    | some e => e ∈ R ∧ e ∉ F ∧ e ∈ G.bundle (endpoints x r i).1 (endpoints x r i).2 := by
  let a (j) := namedStep G (R \ F) u K (endpoints x r j).1 (endpoints x r j).2 (w j)
  have p : 0 < ∏ j, a j := pos_of_mul_pos_right pos (coefficient_nn hm x y r)
  have h : 0 < a i := (namedStep_nn G _ up kn _ _ _).lt_of_ne (fun eq =>
    p.ne' (prod_eq_zero (mem_univ i) eq.symm))
  unfold a at h
  cases eq : w i with
  | none => rw [eq] at h; exact h
  | some e => rw [eq] at h; exact namedStep_pos G R F h

end
end MultiTotal.Walk

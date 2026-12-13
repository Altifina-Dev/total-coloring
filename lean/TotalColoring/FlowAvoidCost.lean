import TotalColoring.FlowAvoidMask

/-! A matching step is charged for entry into a visited set.
A jump is charged either for entry or for using an inserted edge. -/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] {S : Finset V} {n : ℕ} {T τ : ℝ}
    (D : System C S n T τ) (H : Transfers V C)

omit [DecidableEq V] in
private theorem removed_pair {A : Matrix V V ℝ} (ha : Kernel A) (m k : V → V → Prop)
    (x : V) :
    removed A (mask A (fun u v => m u v ∨ k u v)) x ≤
      removed A (mask A m) x + removed A (mask A k) x := by
  unfold removed
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases hm : m x y <;> by_cases hk : k x y <;>
    simp [mask, hm, hk, ha.nn x y]

private theorem removed_entry {A : Matrix V V ℝ} (c : C) {b : ℝ} (bp : 0 ≤ b)
    (low : ∀ x, x ∉ H.used c → ∑ y ∈ H.used c, A x y ≤ b) (x : V) :
    removed A (mask A (H.enter c)) x ≤ b := by
  by_cases hx : x ∈ H.used c
  · simpa [removed, mask, Transfers.enter, hx] using bp
  refine le_trans (le_of_eq ?_) (low x hx)
  conv_rhs => rw [← univ_inter (H.used c), ← sum_ite_mem]
  apply sum_congr rfl
  intro y _
  by_cases hy : y ∈ H.used c <;> simp [mask, Transfers.enter, hx, hy]

theorem avoid_cost (c : C) {a b : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b)
    (first : ∀ x, x ∉ H.used c → ∑ y ∈ H.used c, D.M c x y ≤ b)
    (jump : ∀ x, x ∉ H.used c → ∑ y ∈ H.used c, (D.R c + D.K c) x y ≤ 2*a*D.p)
    (degree : ∀ x, ((univ.filter (H.insertedAt x)).card : ℝ) ≤ 2*a)
    (x : V) (hx : x ∉ H.used c) :
    ∑ y, mass (D.avoidWeights H) c x y ≤
      ((n:ℝ)+2)*b + ((n:ℝ)+1)*(4*a*D.p) := by
  let k := D.kernels c
  let A := damped (D.R c) (D.K c) D.σ D.t
  have pp := k.cap_nn
  have del := mask_deletion k.estimates.toLaw k.matching k.reduced (H.enter c) (H.blocked c)
  have jump' (u : V) (hu : u ∉ H.used c) : ∑ v ∈ H.used c, A u v ≤ 2*a*D.p :=
    (sum_le_sum fun v _ => k.reduced_le u v).trans (jump u hu)
  have cap (u v : V) : A u v ≤ D.p := (k.reduced_le u v).trans ((D.expand c).cap u v)
  have second (u : V) : removed A (mask A (H.blocked c)) u ≤ 4*a*D.p := by
    refine le_trans (removed_pair k.reduced (H.enter c) H.insertedAt u) ?_
    have e := removed_entry H c (by positivity) jump' u
    have i := removed_cap pp cap H.insertedAt degree u
    exact (add_le_add e i).trans_eq (by ring)
  have charge := path_charge (S := S) (M := D.M c) (R := D.R c) (K := D.K c)
    (σ := D.σ) (t := D.t) (n := n) (T := T) (H.enter c) (H.blocked c) x
  have bound := del.cost_max bp (by positivity) (removed_entry H c bp first) second (n+1) x
  rw [Nat.cast_succ, add_assoc (n:ℝ) 1 1, one_add_one_eq_two] at bound
  refine le_trans (le_of_eq ?_) (charge.trans_le ((del.deleted_le n _ x).trans bound))
  refine sum_congr rfl fun y _ => ?_
  rw [mass, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [avoidWeights, H.badRoute_iff, H.first_entry _ _ _ _ _ hx]
  rfl

end
end TotalColoring.Oriented.System

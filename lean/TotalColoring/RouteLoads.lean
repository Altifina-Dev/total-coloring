import TotalColoring.RouteMenu

/-! Local loads for the single-orientation index used by selection.
All inequalities hold for any subfamily of the paths. -/

namespace TotalColoring.Oriented.System

open StoppedWalk Finset
open scoped Classical
noncomputable section

abbrev Test (V : Type) := V → V → ∀ i : ℕ, Jumps V (i + 2) → Prop

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {S : Finset V} {n : ℕ} {T τ : ℝ} (D : System C S n T τ)

def usesTest (E : Test V) (q : Trial V C n) :=
  E q.2.1 q.2.2.1 q.2.2.2.1.val q.2.2.2.2

def testsAt (n : ℕ) (j : C) (E : Test V) : Finset (Trial V C n) :=
  univ.filter fun q => q.1 = j ∧ usesTest E q

theorem charge (j : C) (E : Test V) :
    ∑ q ∈ testsAt n j E, full S D.weights q ≤
      ∑ x ∈ S, ∑ y, ∑ i ∈ range n, ∑ z : Jumps V (i + 2),
        if E x y i z then pathWeight S (D.M j) (D.R j) (D.K j) D.σ D.t n T x y i z else 0 := by
  let f (x y : V) (r : Route V n) :=
    if E x y r.1.val r.2 then full S D.weights (j, x, y, r) else 0
  have eq : ∑ q ∈ testsAt n j E, full S D.weights q = ∑ x ∈ S, ∑ y, ∑ r, f x y r := by
    rw [testsAt, sum_filter]
    simp only [Fintype.sum_prod_type]
    rw [sum_eq_single j]
    · refine Eq.trans ?_ (sum_subset (subset_univ S) ?_).symm
      · simp only [usesTest, f, true_and]
      · intro x _ no
        simp [f, full, keep, no]
    · intro k _ h
      simp [h]
    · simp
  rw [eq]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  refine sum_le_sum fun i _ => sum_le_sum fun z _ => ?_
  unfold f
  simp only
  split
  · exact (bounds S D.weights D.nonneg (j, x, y, ⟨i, z⟩)).2
  · exact le_rfl

def through (v : V) : Test V := fun x y i z => v ∈ vertices (i + 2) x y z

def traverse (u v : V) : Test V := fun _ _ _ z => ∃ k, sameEdge u v (z k).1 (z k).2

def endsIn (U : Finset V) : Test V := fun _ y _ _ => y ∈ U

theorem through_bound (j : C) (v : V) :
    ∑ q ∈ testsAt n j (through v), full S D.weights q ≤ 2 * (n : ℝ) + 4 := by
  refine (D.charge j (through v)).trans ?_
  refine le_trans (le_of_eq ?_) ((D.kernels j).vertex_use (n := n) (T := T) v)
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun z _ => ?_
  unfold through
  split_ifs <;> rfl

theorem traverse_bound (j : C) (u v : V) :
    ∑ q ∈ testsAt n j (traverse u v), full S D.weights q ≤ 2 * ((n : ℝ) + 1) * D.p := by
  refine (D.charge j (traverse u v)).trans ?_
  refine le_trans (le_of_eq ?_) ((D.kernels j).edge_use (n := n) (T := T) (D.expand j) u v)
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun z _ => ?_
  unfold traverse
  split_ifs <;> rfl

theorem endsIn_bound (j : C) (U : Finset V) (away : Disjoint U S) {m η d : ℝ}
    (size : (U.card : ℝ) ≤ 2 * m)
    (weight : ∑ y ∈ U, ∑ z, D.R j y z ≤ 4 * η * d)
    (scale : 4 * η * d ≤ D.t * m) :
    ∑ q ∈ testsAt n j (endsIn U), full S D.weights q ≤ 3 * D.t * m := by
  refine (D.charge j (endsIn U)).trans ?_
  refine le_trans (le_of_eq ?_)
    ((D.kernels j).accepted_core (n := n) (T := T) U away size weight scale)
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [← univ_inter U, ← sum_ite_mem]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ U <;> simp [endsIn, hy, path_sum]

end
end TotalColoring.Oriented.System

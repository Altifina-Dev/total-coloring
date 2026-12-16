import MultiTotal.Counts
import TotalColoring.KernelRoundCost
import Mathlib.Algebra.BigOperators.Field

/-!
## The actual reserve steps

A retained edge name carries weight 1 / k in each direction. The row sum
counts incident names. A cut counts a crossing name once and an internal
sum counts an internal name twice. Parallel edges remain distinct throughout.
-/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E]
    (G : Graph V E) (R : Finset E) (k : ℝ)

def actual : Matrix V V ℝ :=
  Matrix.of fun x y => ((R ∩ G.bundle x y).card : ℝ) / k

theorem actual_apply (x y : V) :
    actual G R k x y = ((R ∩ G.bundle x y).card : ℝ) / k := rfl

theorem actual_nonneg {k : ℝ} (hk : 0 ≤ k) (x y : V) : 0 ≤ actual G R k x y :=
  div_nonneg (Nat.cast_nonneg _) hk

theorem actual_sym : (actual G R k)ᵀ = actual G R k := by
  ext x y
  have eq : G.bundle y x = G.bundle x y := by
    ext e
    simp only [Graph.bundle, mem_filter]
    grind
  rw [Matrix.transpose_apply, actual_apply, actual_apply, eq]

theorem actual_diag (x : V) : actual G R k x x = 0 := by
  simp [actual_apply, Graph.bundle]

theorem actual_union {R S : Finset E} (disj : Disjoint R S) :
    actual G (R ∪ S) k = actual G R k + actual G S k := by
  ext x y
  rw [Matrix.add_apply, actual_apply, actual_apply, actual_apply, union_inter_distrib_right,
    card_union_of_disjoint (disj.mono inter_subset_left inter_subset_left), Nat.cast_add, add_div]

theorem actual_mono {R S : Finset E} {k : ℝ} (hk : 0 ≤ k) (sub : R ⊆ S) (x y : V) :
    actual G R k x y ≤ actual G S k x y :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (inter_subset_inter sub (Subset.refl _)))) hk

theorem actual_lower {k : ℝ} (hk : 0 ≤ k) {x y : V} {e : E}
    (he : e ∈ R) (hb : e ∈ G.bundle x y) :
    1 / k ≤ actual G R k x y := by
  apply div_le_div_of_nonneg_right _ hk
  exact Nat.one_le_cast.mpr (card_pos.mpr ⟨e, mem_inter.mpr ⟨he, hb⟩⟩)

theorem actual_cap_of {k : ℝ} (hk : 0 ≤ k) {m : ℕ}
    (hm : ∀ x y, (R ∩ G.bundle x y).card ≤ m) (x y : V) :
    actual G R k x y ≤ m / k :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (hm x y)) hk

theorem actual_cap [Fintype V] {k : ℝ} (hk : 0 ≤ k) {m : ℕ}
    (hm : G.mu ≤ m) (x y : V) : actual G R k x y ≤ m / k :=
  actual_cap_of G R hk
    (fun u v => (card_le_card inter_subset_right).trans ((G.bundle_le u v).trans hm)) x y

theorem actual_to [DecidableEq V] (S : Finset V) (x : V) :
    ∑ y ∈ S, actual G R k x y =
      (((G.star R x).filter (fun e => (if G.a e = x then G.b e else G.a e) ∈ S)).card : ℝ) / k := by
  let f (e : E) := if G.a e = x then G.b e else G.a e
  let L := (G.star R x).filter fun e => f e ∈ S
  have into : (L : Set E).MapsTo f S := fun _ h => (mem_filter.mp h).2
  have fiber (y : V) (hy : y ∈ S) : L.filter (fun e => f e = y) = R ∩ G.bundle x y := by
    ext e
    simp only [L, mem_filter, Graph.mem_star, mem_inter, Graph.bundle, mem_univ, true_and]
    have ne := G.ne e
    unfold f
    split <;> grind [Graph.Inc]
  change ∑ y ∈ S, actual G R k x y = (L.card : ℝ) / k
  simp only [actual_apply, ← sum_div, ← Nat.cast_sum]
  rw [card_eq_sum_card_fiberwise into]
  exact congrArg (fun n : ℕ => (n : ℝ) / k)
    (sum_congr rfl fun y hy => congrArg card (fiber y hy).symm)

theorem actual_inside (U : Finset V) :
    (∑ x ∈ U, ∑ y ∈ U, actual G R k x y) =
      2 * ((R ∩ G.inside U).card : ℝ) / k := by
  have row (x : V) (hx : x ∈ U) :
      ∑ y ∈ U, actual G R k x y = ((G.star (R ∩ G.inside U) x).card : ℝ) / k := by
    rw [actual_to]
    congr 3
    ext e
    simp only [mem_filter, Graph.mem_star, mem_inter, Graph.inside, mem_univ, true_and]
    split <;> grind [Graph.Inc]
  have count : (∑ x ∈ U, (G.star (R ∩ G.inside U) x).card) =
      2 * (R ∩ G.inside U).card := by
    rw [G.sum_inc]
    calc
      _ = ∑ _e ∈ R ∩ G.inside U, 2 := by
        apply sum_congr rfl
        intro e he
        obtain ⟨_, a, b⟩ := mem_filter.mp (mem_inter.mp he).2
        simp [a, b]
      _ = _ := by simp [mul_comm]
  rw [sum_congr rfl row, ← sum_div, ← Nat.cast_sum, count, Nat.cast_mul, Nat.cast_ofNat]

variable [Fintype V]

theorem actual_row (x : V) :
    ∑ y, actual G R k x y = ((G.star R x).card : ℝ) / k := by
  rw [actual_to]
  simp

theorem actual_cut (U : Finset V) :
    cut (actual G R k) U = ((R ∩ G.boundary U).card : ℝ) / k := by
  have row (x : V) (hx : x ∈ U) :
      ∑ y ∈ Uᶜ, actual G R k x y = ((G.star (R ∩ G.boundary U) x).card : ℝ) / k := by
    rw [actual_to]
    congr 3
    ext e
    simp only [mem_filter, Graph.mem_star, mem_inter, Graph.boundary, mem_compl,
      mem_univ, true_and]
    split <;> grind [Graph.Inc]
  have count : (∑ x ∈ U, (G.star (R ∩ G.boundary U) x).card) =
      (R ∩ G.boundary U).card := by
    rw [G.sum_inc]
    calc
      _ = ∑ _e ∈ R ∩ G.boundary U, 1 := by
        apply sum_congr rfl
        intro e he
        have cross := (mem_filter.mp (mem_inter.mp he).2).2
        by_cases a : G.a e ∈ U <;> by_cases b : G.b e ∈ U <;> simp [a, b] at cross ⊢
      _ = _ := by simp
  rw [cut_sum, sum_congr rfl row, ← sum_div, ← Nat.cast_sum, count]

theorem actual_kernel {k : ℝ} (hk : 0 < k) (deg : ∀ x, ((G.star R x).card : ℝ) ≤ k) :
    Kernel (actual G R k) := by
  refine ⟨actual_nonneg G R hk.le, actual_sym G R k, ?_⟩
  intro x
  rw [actual_row, div_le_iff₀ hk, one_mul]
  exact deg x

end
end MultiTotal.Walk

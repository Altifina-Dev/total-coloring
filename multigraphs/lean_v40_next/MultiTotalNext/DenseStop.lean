import Overfull.V64WeightedPartition

/-! Weighted refinement for an arbitrary fixed order bound in Lemma 6.2.
Adapted from PartitionRank and V64WeightedPartition in Overfull,
commit 318aa42fafb03caed4bfacd8c680791283c40fe3. -/

namespace Overfull.V64.WidePartition

open Overfull.V64.WeightedPartition
open Finset Overfull.Partition Overfull.Refinement Overfull.V64.WeightedRefinement
open scoped Classical

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
theorem rank_lt (M : ℕ) (hp : 0 < M) (c : V → I) {m : ℝ} (hm : 0 < m) (order : (Fintype.card V : ℝ) ≤ 2*M*m) :
    (large c m).card < 20*M := by
  let A := large c m
  have disjoint : (↑A : Set I).PairwiseDisjoint (fiber c) := by
    intro i _ j _ hn
    apply Finset.disjoint_left.mpr
    intro v hi hj
    exact hn ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  have cap : (∑ i ∈ A, (fiber c i).card) ≤ Fintype.card V := by
    rw [← Finset.card_biUnion disjoint]
    exact Finset.card_le_univ _
  have cap' : (∑ i ∈ A, ((fiber c i).card : ℝ)) ≤ Fintype.card V := by exact_mod_cast cap
  change A.card < 20*M
  by_contra! hh
  have hn : A.Nonempty := Finset.card_pos.mp (by omega)
  have pos := Finset.sum_lt_sum_of_nonempty hn (fun i hi =>
    (show m/10 < ((fiber c i).card : ℝ) from (Finset.mem_filter.mp hi).2))
  simp only [Finset.sum_const, nsmul_eq_mul] at pos
  have hh' : (20 : ℝ)*M ≤ A.card := by exact_mod_cast hh
  nlinarith [mul_le_mul_of_nonneg_right hh' hm.le]
omit [Fintype V] [DecidableEq V] in
private theorem crossing_comm (w : V × V → ℕ) (sym : ∀ x y, w (x,y) = w (y,x))
    (S T : Finset V) : crossingMass w S T = crossingMass w T S := by
  unfold crossingMass row
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sym _ _

private theorem sum_crossing (w : V × V → ℕ) (S T : Finset V) :
    (∑ p : V × V, if p.1 ∈ S ∧ p.2 ∈ T then w p else 0) = crossingMass w S T := by
  classical
  rw [Fintype.sum_prod_type]
  have inner (x : V) : (∑ y : V, if x ∈ S ∧ y ∈ T then w (x,y) else 0) =
      if x ∈ S then row w T x else 0 := by
    by_cases h : x ∈ S <;> simp [h, row]
  rw [sum_congr rfl fun x _ => inner x]
  simp [crossingMass]

private theorem split_mass (w : V × V → ℕ) (sym : ∀ x y, w (x,y) = w (y,x))
    (c : V → I) (i : I) (S : Finset V) (sub : S ⊆ fiber c i) :
    cutWeight w c (bit S) = 2 * crossingMass w S (fiber c i \ S) := by
  classical
  let T := fiber c i \ S
  have eq (p : V × V) :
      (if c p.1 = c p.2 ∧ bit S p.1 ≠ bit S p.2 then w p else 0) =
      (if p.1 ∈ S ∧ p.2 ∈ T then w p else 0) +
      (if p.1 ∈ T ∧ p.2 ∈ S then w p else 0) := by
    rcases p with ⟨x,y⟩
    have mem {v : V} (hv : v ∈ S) : c v = i := (mem_filter.mp (sub hv)).2
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases h : c x = c y <;>
      (simp_all [bit, T, fiber] <;> grind)
  unfold cutWeight
  rw [sum_congr rfl (fun p _ => eq p), sum_add_distrib, sum_crossing, sum_crossing,
    crossing_comm w sym T S, two_mul]

omit [Fintype V] [DecidableEq V] in
private theorem row_mono (w : V × V → ℕ) {S T : Finset V} (s : S ⊆ T) (x : V) :
    row w S x ≤ row w T x := sum_le_sum_of_subset_of_nonneg s (by simp)

omit [DecidableEq V] in
private theorem few_small (w : V × V → ℕ) (c : V → I) {d N scale t : ℝ}
    (scalePos : 0 < scale) (Npos : 0 < N) (density : N/6 ≤ d)
    (weights : ∀ x y, (w (x,y) : ℝ) ≤ scale)
    (degrees : ∀ x, (row w univ x : ℝ) / scale ≤ d)
    (budget : loss w c d scale ≤ 81*t*N^2) :
    ((smallVertices c N).card : ℝ) ≤ 1215*t*N := by
  let f (x : V) := d - (row w (fiber c (c x)) x : ℝ) / scale
  have pos (x : V) : 0 ≤ f x := by
    have sub : (row w (fiber c (c x)) x : ℝ) ≤ row w univ x := by
      exact_mod_cast row_mono w (subset_univ _) x
    exact sub_nonneg.mpr ((div_le_div_of_nonneg_right sub scalePos.le).trans (degrees x))
  have small (x : V) (hx : x ∈ smallVertices c N) : N/15 ≤ f x := by
    have size : ((fiber c (c x)).card : ℝ) ≤ N/10 := (mem_filter.mp hx).2
    have sum : (row w (fiber c (c x)) x : ℝ) ≤ (fiber c (c x)).card * scale := by
      simpa [row] using sum_le_sum (s := fiber c (c x)) (fun y _ => weights x y)
    have divided := (div_le_iff₀ scalePos).mpr sum
    dsimp [f]
    linarith
  have charge : ((smallVertices c N).card : ℝ) * (N/15) ≤ ∑ x, f x := by
    calc
      _ = ∑ _x ∈ smallVertices c N, (N/15) := by simp
      _ ≤ ∑ x ∈ smallVertices c N, f x := sum_le_sum small
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => pos x
  rw [loss_eq] at budget
  change (∑ x, f x) ≤ _ at budget
  apply le_of_mul_le_mul_right _ Npos
  nlinarith

theorem wide_stop (M : ℕ) (mp : 0 < M) (w : V × V → ℕ) (sym : ∀ x y, w (x,y) = w (y,x))
    (σ : V ≃ V) (invol : Function.Involutive σ) (preserves : ∀ x y, w (σ x, σ y) = w (x,y))
    (N d scale : ℝ) (Npos : 0 < N) (scalePos : 0 < scale)
    (order : (Fintype.card V : ℝ) ≤ 2*N) (ratio : N = M*d) (dp : 0 < d)
    (weights : ∀ x y, (w (x,y) : ℝ) ≤ scale)
    (degrees : ∀ x, (row w univ x : ℝ) / scale ≤ d)
    (t : ℕ → ℝ) (positive : ∀ j, 0 < t j) (growth_t : ∀ j < 20*M, 2*t j ≤ t (j+1))
    (tiny : ∀ j, t j * (M:ℝ)^2 ≤ 1/1000000)
    (initial : loss w (fun _ : V => ()) d scale ≤ t 0 * N^2) :
    ∃ j < 20*M, ∃ (I : Type) (eqI : DecidableEq I) (c : V → I), letI := eqI
      Stable c σ ∧ loss w c d scale ≤ 81*t j*N^2 ∧
        ∀ i, Balanced w (fiber c i) d (t (j+1)*N^2) scale := by
  classical
  let B (j : ℕ) := 81*t j*N^2
  suffices run : ∀ fuel j : ℕ, j+fuel = 20*M → ∀ (I : Type) [DecidableEq I] (c : V → I),
      Stable c σ → loss w c d scale ≤ B j → j ≤ (large c d).card →
      ∃ k < 20*M, ∃ (K : Type) (eqK : DecidableEq K) (p : V → K), letI := eqK
        Stable p σ ∧ loss w p d scale ≤ 81*t k*N^2 ∧
          ∀ i, Balanced w (fiber p i) d (t (k+1)*N^2) scale by
    exact run (20*M) 0 (Nat.zero_add _) Unit (fun _ => ()) (fun _ _ => Iff.rfl) (by
      dsimp [B]
      nlinarith only [initial, mul_pos (positive 0) (sq_pos_of_pos Npos)])
      (Nat.zero_le _)
  intro fuel
  induction fuel with
  | zero =>
    intro j endStage I eqI c _ _ rank
    have := rank_lt M mp c dp (by rw [ratio] at order; linarith)
    omega
  | succ fuel ih =>
    intro j stage I eqI c stable budget rank
    by_cases done : ∀ i, Balanced w (fiber c i) d (t (j+1)*N^2) scale
    · exact ⟨j, by omega, I, eqI, c, stable, budget, done⟩
    simp only [Balanced, not_forall, not_le, exists_prop] at done
    obtain ⟨i,S,sub,left,right,sparse⟩ := done
    let c' := refine c σ S
    have growth := symmetric_refinement w c σ S stable preserves
    rw [split_mass w sym c i S sub] at growth
    have divided := div_le_div_of_nonneg_right
      (show (internalWeight w c : ℝ) ≤ internalWeight w c' +
        2*(2*(crossingMass w S (fiber c i \ S):ℝ)) by exact_mod_cast growth) scalePos.le
    rw [add_div, mul_div_assoc, mul_div_assoc] at divided
    have enlarge := mul_le_mul_of_nonneg_right (growth_t j (by omega)) (sq_nonneg N)
    have next : loss w c' d scale ≤ B (j+1) := by
      dsimp [WeightedPartition.loss, B] at budget ⊢
      linarith only [divided, budget, sparse, enlarge,
        mul_pos (positive (j+1)) (sq_pos_of_pos Npos)]
    have charge : loss w c' d scale ≤ 81*(t (j+1) * (M:ℝ)^2)*d^2 := by
      apply next.trans
      dsimp [B]
      rw [ratio]
      nlinarith only []
    have small := few_small w c' scalePos dp (by linarith) weights degrees charge
    have below : ((smallVertices c' d).card : ℝ) < d/40 := by
      have := mul_le_mul_of_nonneg_right (tiny (j+1)) dp.le
      linarith
    have inc := rank_increases c σ S i sub left right below
    exact ih (j+1) (by omega) _ c' (refine_stable stable invol S) next (rank.trans_lt inc)
end Overfull.V64.WidePartition

import TotalColoring.Extraction
import Mathlib.Tactic.FieldSimp

/-!
# Choosing the rows of a replacement graph

We use a deterministic alternative to the random row choice in the padding
lemma. Each long-side vertex chooses a prescribed number of distinct short-side
neighbors. Choose each new row to minimize the sum of squared deviations of
its intersections with earlier rows. Summing the local optimality inequalities
over single exchanges bounds that sum, independently of the earlier choices.
-/

namespace TotalColoring.Host

open Finset
open scoped Classical

noncomputable section

variable {X Z : Type} [DecidableEq Z]

def hit (S : Finset Z) (z : Z) : ℝ := if z ∈ S then 1 else 0

def overlap (S T : Finset Z) : ℝ := ∑ z ∈ S, hit T z

theorem overlap_card (S T : Finset Z) : overlap S T = (S ∩ T).card := by
  unfold overlap hit
  rw [← sum_filter]
  simp [filter_mem_eq_inter]

theorem overlap_comm (S T : Finset Z) : overlap S T = overlap T S := by
  rw [overlap_card, overlap_card, inter_comm]

theorem hit_sq (S : Finset Z) (z : Z) : hit S z ^ 2 = hit S z := by
  unfold hit
  split <;> norm_num

variable [Fintype Z]

theorem sum_hit (S : Finset Z) : ∑ z, hit S z = S.card := by
  simpa [overlap] using overlap_card univ S

theorem overlap_eq (S T : Finset Z) : overlap S T = ∑ z, hit S z * hit T z := by
  simp only [hit, ite_mul, one_mul, zero_mul, ← sum_filter]
  simp [overlap, hit, filter_mem_eq_inter]

/-- Difference from the common-neighbor count predicted by the two row sizes. -/
def dev (S T : Finset Z) : ℝ :=
  overlap S T - (S.card : ℝ) * T.card / Fintype.card Z

theorem dev_comm (S T : Finset Z) : dev S T = dev T S := by
  unfold dev
  rw [overlap_comm, mul_comm]

theorem dev_diagonal [Nonempty Z] (S : Finset Z) :
    dev S S ^ 2 ≤ (S.card : ℝ) ^ 2 := by
  have pos : 0 < (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  have le : (S.card : ℝ) ≤ Fintype.card Z := by exact_mod_cast card_le_univ S
  have lower : (S.card : ℝ) * S.card / Fintype.card Z ≤ S.card := by
    rw [div_le_iff₀ pos]
    exact mul_le_mul_of_nonneg_left le (by positivity)
  rw [dev, overlap_card, inter_self]
  exact pow_le_pow_left₀ (sub_nonneg.mpr lower) (sub_le_self _ (by positivity)) _

theorem exchange_sq (S T : Finset Z) {u v : Z} (hu : u ∈ S) (hv : v ∈ Sᶜ) :
    dev (insert v (S.erase u)) T ^ 2 ≤
      dev S T ^ 2 + (2 * dev S T * (hit T v - hit T u) + 1) := by
  have fresh : v ∉ S.erase u := fun h => mem_compl.mp hv (mem_erase.mp h).2
  have card : (insert v (S.erase u)).card = S.card := by
    rw [card_insert_of_notMem fresh, card_erase_add_one hu]
  have change : dev (insert v (S.erase u)) T = dev S T + (hit T v - hit T u) := by
    unfold dev overlap
    rw [card, sum_insert fresh]
    linarith only [sum_erase_add S (hit T) hu]
  have bound : (hit T v - hit T u) ^ 2 ≤ 1 := by
    unfold hit
    split_ifs <;> norm_num
  rw [change]
  linarith only [bound]

theorem exchange_sum [Nonempty Z] (S T : Finset Z) :
    (∑ u ∈ S, ∑ v ∈ Sᶜ, (hit T v - hit T u)) = -(Fintype.card Z : ℝ) * dev S T := by
  have size : (Sᶜ.card : ℝ) + S.card = Fintype.card Z := by
    exact_mod_cast card_compl_add_card S
  have total : ∑ v ∈ Sᶜ, hit T v + overlap S T = T.card := by
    rw [overlap, ← sum_union disjoint_compl_left, union_comm, union_compl, sum_hit]
  have pos : 0 < (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  change S.card * (∑ v ∈ Sᶜ, hit T v) - Sᶜ.card * overlap S T = _
  unfold dev
  field_simp
  linarith only [congrArg (fun y : ℝ => y * overlap S T) size,
    congrArg (fun y : ℝ => (S.card : ℝ) * y) total]

/-- Choose one more row of a given size, with a bound on all earlier overlaps. -/
theorem next_row [Nonempty Z] (Q : Finset X) (F : X → Finset Z)
    (p : ℕ) (cap : p ≤ Fintype.card Z) :
    ∃ S : Finset Z, S.card = p ∧ (∑ x ∈ Q, dev S (F x) ^ 2) ≤ (Q.card : ℝ) * p := by
  let choices := powersetCard p (univ : Finset Z)
  have ne : choices.Nonempty := by
    rw [powersetCard_nonempty, card_univ]
    exact cap
  obtain ⟨S, hS, best⟩ := exists_min_image choices (fun R => ∑ x ∈ Q, dev R (F x) ^ 2) ne
  have size := (mem_powersetCard.mp hS).2
  let score := fun x u v => 2 * dev S (F x) * (hit (F x) v - hit (F x) u) + 1
  have one (u : Z) (hu : u ∈ S) (v : Z) (hv : v ∈ Sᶜ) : 0 ≤ ∑ x ∈ Q, score x u v := by
    have fresh : v ∉ S.erase u := fun h => mem_compl.mp hv (mem_erase.mp h).2
    have valid : insert v (S.erase u) ∈ choices := by
      exact mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_insert_of_notMem fresh, card_erase_add_one hu, size]⟩
    have le : (∑ x ∈ Q, dev S (F x) ^ 2) ≤
        ∑ x ∈ Q, (dev S (F x) ^ 2 + score x u v) :=
      (best _ valid).trans (sum_le_sum fun x _ => exchange_sq S (F x) hu hv)
    rw [sum_add_distrib] at le
    linarith only [le]
  have sum (x : X) : (∑ u ∈ S, ∑ v ∈ Sᶜ, score x u v) =
      -(2 * (Fintype.card Z : ℝ)) * dev S (F x) ^ 2 + (S.card : ℝ) * Sᶜ.card := by
    simp only [score, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    rw [exchange_sum]
    ring
  have full : 0 ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, ∑ x ∈ Q, score x u v :=
    sum_nonneg fun u hu => sum_nonneg fun v hv => one u hu v hv
  have swap (u : Z) :
      (∑ v ∈ Sᶜ, ∑ x ∈ Q, score x u v) = ∑ x ∈ Q, ∑ v ∈ Sᶜ, score x u v := sum_comm
  simp_rw [swap] at full
  rw [sum_comm] at full
  simp_rw [sum] at full
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at full
  refine ⟨S, size, ?_⟩
  have pos : 0 < (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  have sc : (Sᶜ.card : ℝ) ≤ Fintype.card Z := by exact_mod_cast card_le_univ _
  rw [← size]
  apply le_of_mul_le_mul_right _ (show 0 < 2 * (Fintype.card Z : ℝ) by positivity)
  linarith only [full, mul_le_mul_of_nonneg_left sc
    (show 0 ≤ (Q.card : ℝ) * S.card by positivity),
    show 0 ≤ (Q.card : ℝ) * S.card * Fintype.card Z by positivity]

def energy (F : X → Finset Z) (Q : Finset X) : ℝ :=
  ∑ x ∈ Q, ∑ y ∈ Q, dev (F x) (F y) ^ 2

/-- All rows can be chosen with their prescribed sizes. -/
theorem low_energy [Nonempty Z] (Q : Finset X) (p : X → ℕ) {d : ℕ}
    (cap : ∀ x, p x ≤ d) (size : d ≤ Fintype.card Z) :
    ∃ F : X → Finset Z, (∀ x ∈ Q, (F x).card = p x) ∧
      energy F Q ≤ (Q.card : ℝ) ^ 2 * d + Q.card * (d : ℝ) ^ 2 := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp [energy]⟩
  | @insert x Q fresh ih =>
    obtain ⟨F, rows, bound⟩ := ih
    obtain ⟨S, width, est⟩ := next_row Q F (p x) ((cap x).trans size)
    let T := Function.update F x S
    have old {y : X} (hy : y ∈ Q) : T y = F y :=
      Function.update_of_ne (show y ≠ x from fun e => fresh (e ▸ hy)) _ _
    have new : T x = S := Function.update_self _ _ _
    refine ⟨T, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact new ▸ width
      · rw [old hy]
        exact rows y hy
    have contribution (u : Finset Z) :
        (∑ y ∈ insert x Q, dev u (T y) ^ 2) =
          dev u S ^ 2 + ∑ y ∈ Q, dev u (F y) ^ 2 := by
      rw [sum_insert fresh, new]
      congr 1
      exact sum_congr rfl fun y hy => by rw [old hy]
    have eq : energy T (insert x Q) = dev S S ^ 2 +
        2 * (∑ y ∈ Q, dev S (F y) ^ 2) + energy F Q := by
      unfold energy
      rw [sum_insert fresh, new, contribution]
      have sub (y : X) (hy : y ∈ Q) :
          (∑ z ∈ insert x Q, dev (T y) (T z) ^ 2) =
            dev S (F y) ^ 2 + ∑ z ∈ Q, dev (F y) (F z) ^ 2 := by
        rw [old hy, contribution, dev_comm (F y) S]
      rw [sum_congr rfl sub, sum_add_distrib]
      ring
    have pc : (p x : ℝ) ≤ d := by exact_mod_cast cap x
    have diag : dev S S ^ 2 ≤ (d : ℝ) ^ 2 := by
      apply le_trans (dev_diagonal S)
      rw [width]
      exact pow_le_pow_left₀ (by positivity) pc _
    rw [eq, card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one]
    linarith only [bound, est, diag, mul_le_mul_of_nonneg_left pc
      (show 0 ≤ (Q.card : ℝ) by positivity), show 0 ≤ (d : ℝ) by positivity]

end

end TotalColoring.Host

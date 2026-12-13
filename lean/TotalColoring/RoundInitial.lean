import TotalColoring.RoundApprox
import TotalColoring.RoundInvariant

/-! Choose the common frequency tolerance before choosing the list
length. The accumulated approximation error over all colors is at
most the length, even when testing every vertex or ordered pair. -/

namespace TotalColoring.Round

open Finset Split
open scoped Classical

variable {V C : Type} [Fintype C]

private theorem initial_sum (f g : C → ℝ) {k z ε : ℝ} (pos : 0 ≤ k)
    (small : (Fintype.card C : ℝ) * z * ε ≤ 1)
    (point : ∀ c, |f c - k * g c| ≤ k * (z * ε)) :
    |(∑ c, f c) - k * (∑ c, g c)| ≤ k := by
  rw [Finset.mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => point c).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_univ, mul_left_comm, ← mul_assoc (Fintype.card C : ℝ)]
  exact mul_le_of_le_one_right pos small

theorem initial [Fintype V] (F : C → SimpleGraph V) (T : Finset (Finset V)) (d : ℕ)
    (a b L : ℝ)
    (lists : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ m ≥ n,
      ∃ M : C → Fin (2 ^ m) → SimpleGraph V, ∀ i, ListBounds (F i) m a b ε (M i)) :
    ∃ (m : ℕ) (M : C → Fin (2 ^ m) → SimpleGraph V), Good F T d a b L m M := by
  let v : ℝ := Fintype.card V
  let D := (Fintype.card C : ℝ) * (v + v ^ 2) + 1
  let ε := 1 / D
  have vn : 0 ≤ v := Nat.cast_nonneg _
  have dp : 0 < D := by unfold D; positivity
  have ep : 0 < ε := one_div_pos.mpr dp
  have fit (z : ℝ) (hz : z ≤ v + v ^ 2) : (Fintype.card C : ℝ) * z * ε ≤ 1 := by
    unfold ε
    rw [← mul_div_assoc, mul_one, div_le_one dp]
    exact (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)
  obtain ⟨m, ready⟩ := lists ε ep
  obtain ⟨M, bounds⟩ := ready m le_rfl
  have kp : 0 ≤ (2 : ℝ) ^ m := by positivity
  refine ⟨m, M, fun c i => ((bounds c).1 i).1, fun c i => ((bounds c).1 i).2, ?_, ?_⟩
  · intro S _
    have est := initial_sum (fun c => ∑ i, losses (M c i) S) (fun _ => b * S.card)
      kp (fit v (le_add_of_nonneg_right (sq_nonneg _))) (fun c => (bounds c).misses ep.le S)
    rw [sum_const, nsmul_eq_mul, card_univ] at est
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact est.trans (le_add_of_nonneg_right (by unfold err; positivity))
  · intro S _
    have est := initial_sum (fun c => ∑ i, edges (M c i) S) (fun c => a * edges (F c) S)
      kp (fit (v ^ 2) (le_add_of_nonneg_left vn)) (fun c => (bounds c).internal ep.le S)
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact est.trans (le_add_of_nonneg_right (by unfold eighth; positivity))

end TotalColoring.Round

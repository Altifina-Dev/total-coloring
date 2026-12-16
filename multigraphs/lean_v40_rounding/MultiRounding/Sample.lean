import MultiTotalNext.RoundPick
import MultiRounding.Usage

/-! Initial samples with vertex-dependent misses. Retain the names
of all sampled edges, including any auxiliary copies. -/

namespace MultiTotal.Rounding

open Finset TotalColoring TotalColoring.Round
open scoped Classical
noncomputable section

variable {m : ℕ} {ε : ℝ}

private theorem frequency_sum {X : Type} [Fintype X] (p : Fin (2 ^ m) → X → Prop)
    (q : X → ℝ) (nn : 0 ≤ ε) (close : ∀ x, |freq (m := m) (fun i => p i x) - q x| ≤ ε)
    (T : Finset X) :
    |(∑ i, ∑ x ∈ T, if p i x then (1 : ℝ) else 0) - 2 ^ m * (∑ x ∈ T, q x)| ≤
      2 ^ m * ((Fintype.card X : ℝ) * ε) := by
  have pos : 0 < (2 : ℝ) ^ m := by positivity
  have point (x : X) :
      |(∑ i, if p i x then (1 : ℝ) else 0) - 2 ^ m * q x| ≤ 2 ^ m * ε := by
    calc
      _ = |(2 : ℝ) ^ m * (freq (m := m) (fun i => p i x) - q x)| := by
        rw [sum_boole, mul_sub, freq, mul_div_cancel₀ _ pos.ne']
      _ ≤ _ := by
        rw [abs_mul, abs_of_pos pos]
        exact mul_le_mul_of_nonneg_left (close x) pos.le
  rw [sum_comm, Finset.mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => point x).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_univ T)) nn) pos.le

variable {V C E : Type} [Fintype C] [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {F : C → Finset E} {w : C → E → ℝ} {b : V → ℝ}

structure Law (G : Graph V E) (F : Finset E) (w : E → ℝ) (b : V → ℝ) : Prop where
  dist : ∃ p : Finset E → ℝ, Edmonds.Marginals w p ∧
    (∀ M, 0 < p M → M ⊆ F ∧ G.Matching M) ∧
    ∀ x, (∑ M, if G.star M x = ∅ then p M else 0) = b x

def goal (b : C → V → ℝ) (S : Finset V) := ∑ c, ∑ x ∈ S, b c x

def target (w : C → E → ℝ) (R : Finset E) := ∑ c, ∑ e ∈ R, w c e

theorem samples {U : Finset E} {u : E → ℝ} (law : Law G U u b) (ep : 0 < ε) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ M : Fin (2 ^ m) → Finset E,
      (∀ i, M i ⊆ U ∧ G.Matching (M i)) ∧
      (∀ S : Finset V, |(∑ i, losses (G.view (M i)) S) - 2 ^ m * (∑ x ∈ S, b x)| ≤
        2 ^ m * ((Fintype.card V : ℝ) * ε)) ∧
      ∀ S : Finset E, |usage M S - 2 ^ m * (∑ e ∈ S, u e)| ≤
        2 ^ m * ((Fintype.card E : ℝ) * ε) := by
  obtain ⟨p, ⟨nn, total, edges⟩, good, miss⟩ := law.dist
  obtain ⟨n, ready⟩ := dyadic p nn total ep
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨M, active, close⟩ := ready m hm
  have ok (i) := good _ (active i)
  refine ⟨M, ok, ?_, ?_⟩
  · intro S
    have est (x : V) :
        |freq (m := m) (fun i => free (G.view (M i)) x) - b x| ≤ ε := by
      have z := close (univ.filter fun L => G.star L x = ∅)
      rw [sum_filter, miss] at z
      simpa [freq, G.view_free] using z
    have q := frequency_sum (m := m) (fun i => free (G.view (M i))) b ep.le est S
    simpa only [losses, sum_boole] using q
  · intro S
    have est (e : E) :
        |freq (m := m) (fun i => e ∈ M i) - u e| ≤ ε := by
      have z := close (univ.filter fun L => e ∈ L)
      rw [sum_filter, edges] at z
      simp [freq] at z ⊢
      convert z using 1
      congr!
    have q := frequency_sum (m := m) (fun i e => e ∈ M i) u ep.le est S
    have row (i) : ((M i ∩ S).card:ℝ) = ∑ e ∈ S, if e ∈ M i then (1:ℝ) else 0 := by
      rw [sum_boole,filter_mem_eq_inter,inter_comm]
    unfold usage
    simp_rw [row]
    convert q using 1
    congr!

theorem initial_sum (f g : C → ℝ) {k z ε : ℝ} (pos : 0 ≤ k)
    (small : (Fintype.card C : ℝ) * z * ε ≤ 1)
    (point : ∀ c, |f c - k * g c| ≤ k * (z * ε)) :
    |(∑ c, f c) - k * (∑ c, g c)| ≤ k := by
  rw [Finset.mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => point c).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_univ, mul_left_comm, ← mul_assoc (Fintype.card C : ℝ)]
  exact mul_le_of_le_one_right pos small

end
end MultiTotal.Rounding

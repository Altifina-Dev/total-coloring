import TotalColoring.RestoreRate

/-! The neighborhood tests on the original graph continue to
control all incoming requests even if some of the original edges
are no longer available. -/

namespace TotalColoring.Restore

open Finset Split Round SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A : Finset (Finset V)}
    {B : Finset (Finset (V × V))} {G : SimpleGraph V} {r : ℕ} {J : Fin r → SimpleGraph V}
    {d N j t p : ℕ} {L γ : ℝ}

structure Rows (A : Finset (Finset V)) (B : Finset (Finset (V × V)))
    (d p N : ℕ) : Prop where
  size : ∀ P ∈ B, P.card ≤ d ^ p
  few : ∀ x, (B.filter fun P => x ∈ owners P).card ≤ d ^ p
  cap : ∀ P ∈ B, P.card ≤ 1001 * N * d
  measure : ∀ P ∈ B, Measured A P (1001 * N)

def reserve (L γ : ℝ) := 1 + 1001 * L * (54 / γ)

theorem reserve_ge (lp : 0 < L) (gp : 0 < γ) : 1 ≤ reserve L γ := by
  unfold reserve
  exact le_add_of_nonneg_right (by positivity)

theorem control (h : Picked G A d N j t r L J)
    (dp : 0 < d) (np : 0 < N) (rn : r ≤ N)
    (lp : 0 < L) (gp : 0 < γ) (lim : (N : ℝ) ≤ L * d)
    (fam : Family A d p N) (rows : Rows A B d p N)
    (D W : SimpleGraph V) [DecidableRel D.Adj] [DecidableRel W.Adj]
    (low : ∀ x, D.degree x ≤ d) (orig : ∀ x, D.neighborFinset x ∈ A)
    (sub : W ≤ D) :
    Controlled W A B d p (rate d N r γ) (γ * d / 3) (reserve L γ) (requests J) := by
  have inc (x : V) : W.neighborFinset x ⊆ D.neighborFinset x :=
    fun y hy => (D.mem_neighborFinset x y).mpr (sub ((W.mem_neighborFinset x y).mp hy))
  have cap : 1001 * (N : ℝ) * rate d N r γ ≤ reserve L γ * d := by
    calc
      _ ≤ 1001 * (L * d) * (54 / γ) := mul_le_mul
        (mul_le_mul_of_nonneg_left lim (by norm_num)) (rate_bound dp np rn gp)
        (rate_nonneg _ _ _ gp) (by positivity)
      _ ≤ _ := by unfold reserve; linarith only [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨?_, fun S hs => by have := fam.small S hs; omega, fam.few, ?_, ?_,
    rows.size, rows.few, ?_⟩
  · intro x
    simpa only [card_neighborFinset_eq_degree] using
      (card_le_card (inc x)).trans (by rw [card_neighborFinset_eq_degree]; exact low x :
        (D.neighborFinset x).card ≤ d)
  · intro y
    have est := (abs_le.mp (h.requests_near (orig y))).2
    rw [card_neighborFinset_eq_degree] at est
    rw [rate, div_mul_cancel₀ _ (by positivity)]
    apply (sum_le_sum_of_subset_of_nonneg (inc y) (fun _ _ _ => Nat.cast_nonneg _)).trans
    have scale := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (low y)) (Nat.cast_nonneg (α := ℝ) N)) (Nat.cast_nonneg (α := ℝ) r)
    linarith only [est, scale]
  · intro S hs
    have sz : (S.card : ℝ) ≤ 1001 * N := by exact_mod_cast fam.size S hs
    exact (mul_le_mul_of_nonneg_right sz (rate_nonneg _ _ _ gp)).trans cap
  · intro P hp
    exact ((rows.measure P hp).cap h dp gp (by exact_mod_cast rows.cap P hp)).trans cap

end
end TotalColoring.Restore

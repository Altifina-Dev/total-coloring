import TotalColoring.OddSampleSet
import TotalColoring.EvenHostPowers

/-! Sample at twice the degree to allow four times the degree many tests
per vertex. On large neighborhoods the expected count still dominates
the number of partners needed for the second matching. -/

namespace MultiTotal.Prepare

open Finset TotalColoring.EvenHost

private theorem separation {d k : ℕ} (dp : 0 < d) (big : k^8 ≤ d) :
    (k:ℝ) * error d ≤ scale d := by
  have high : (k:ℝ)^(8:ℕ) ≤ d := by exact_mod_cast big
  have root := Real.rpow_le_rpow (by positivity) high (show 0 ≤ (1:ℝ)/8 by norm_num)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg k)] at root
  norm_num at root
  unfold error scale
  rw [show (7:ℝ)/8 = 1/8 + 3/4 by norm_num,Real.rpow_add (Nat.cast_pos.mpr dp)]
  exact mul_le_mul_of_nonneg_right root (by positivity)

private theorem double_error (d : ℕ) : error (2*d) ≤ 2 * error d := by
  have factor : (2:ℝ)^((3:ℝ)/4) ≤ 2 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (3:ℝ)/4 ≤ 1)).trans_eq (Real.rpow_one _)
  rw [error,Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right factor (by positivity)

private theorem double_rate (d : ℕ) : rate (2*d) ≤ rate d := by
  rw [rate,Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  exact mul_le_of_le_one_left (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))

private theorem enough {d μ n m : ℕ} (mp : 1 ≤ μ) (dp : 0 < d)
    (big : (152*μ)^8 ≤ d) (many : (d:ℝ) ≤ 2*μ*n)
    (close : |(m:ℝ) - n*rate (2*d)| ≤ error (2*d)) : 36*error d ≤ m := by
  have base : scale d ≤ scale (2*d) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) (by norm_num)
  rw [← mean_eq (by omega : 0 < 2*d),Nat.cast_mul,Nat.cast_ofNat] at base
  have high := separation dp big
  rw [Nat.cast_mul,Nat.cast_ofNat] at high
  have pos : 0 < (μ:ℝ) := Nat.cast_pos.mpr mp
  have large := mul_le_mul_of_nonneg_right many (show 0 ≤ rate (2*d) by unfold rate; positivity)
  have hits := mul_le_mul_of_nonneg_left (abs_le.mp close).1 pos.le
  have cost := mul_le_mul_of_nonneg_left (double_error d) pos.le
  apply le_of_mul_le_mul_left _ pos
  linarith only [base,high,large,hits,cost]

theorem sample (N μ : ℕ) (np : 1 ≤ N) (mp : 1 ≤ μ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type} [Fintype V] [DecidableEq V] (T : Finset (Finset V)),
      (∀ t ∈ T, (t.card:ℝ) ≤ 2001*N*d) →
      (∀ x, (T.filter fun t => x ∈ t).card ≤ 4*d) →
      ∃ W : Finset V, ∀ t ∈ T,
        ((W ∩ t).card:ℝ) ≤ 2002*N*scale d ∧
        (t.card ≤ d → ((W ∩ t).card:ℝ) ≤ 2*scale d) ∧
        ((d:ℝ) ≤ 2*μ*t.card → 36*error d ≤ ((W ∩ t).card:ℝ)) := by
  have one : (1:ℝ) ≤ N := by exact_mod_cast np
  obtain ⟨L,ready⟩ := sampling_threshold (2001*N) (by linarith only [one])
  refine ⟨max (max L (37^8)) ((152*μ)^8),?_⟩
  intro d hd V _ _ T size count
  obtain ⟨le,big⟩ := max_le_iff.mp hd
  obtain ⟨ld,sep⟩ := max_le_iff.mp le
  have dp : 0 < d := by omega
  have twice : d ≤ 2*d := by omega
  have budget (t : Finset V) (ht : t ∈ T) : (t.card:ℝ) ≤ 2001*N*((2*d:ℕ):ℝ) :=
    (size t ht).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr twice) (by positivity))
  obtain ⟨W,close⟩ := Sampling.sample_set (ready (2*d) (ld.trans twice)) (dp.trans_le twice)
    T budget (fun x => (count x).trans (by omega))
  refine ⟨W,fun t ht => ?_⟩
  have err : error (2*d) ≤ scale d :=
    (double_error d).trans ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 37)
      (show 0 ≤ error d by unfold error; positivity)).trans (separated dp sep))
  have top : ((W ∩ t).card:ℝ) ≤ t.card * rate d + scale d := by
    have le := mul_le_mul_of_nonneg_left (double_rate d) (Nat.cast_nonneg t.card)
    linarith only [err,le,(abs_le.mp (close t ht)).2]
  have rn : 0 ≤ rate d := by unfold rate; positivity
  refine ⟨?_,?_,fun many => enough mp dp big many (close t ht)⟩
  · have main := mul_le_mul_of_nonneg_right (size t ht) rn
    rw [mul_assoc (2001*(N:ℝ)),mean_eq dp] at main
    have slack := mul_le_mul_of_nonneg_right one (show 0 ≤ scale d by unfold scale; positivity)
    linarith only [top,main,slack]
  · intro small
    have main := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) rn
    rw [mean_eq dp] at main
    linarith only [top,main]

end MultiTotal.Prepare

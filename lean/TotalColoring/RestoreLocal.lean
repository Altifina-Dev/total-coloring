import TotalColoring.SelectionLocalChecks

/-! A polynomial bound on both supports and readers controls the
dependency degree for any finite alphabet. The local lemma returns
an assignment in the support of the given product law. -/

namespace TotalColoring.Restore

open Finset Selection

theorem avoid (p : ℕ) {d : ℕ} (hd : 4 ≤ d)
    {I P A : Type} [DecidableEq I] [Fintype P] [DecidableEq P] [Fintype A]
    (D : Selection.Source P A) (all : Finset I) (U : I → Finset P)
    (E : I → (P → A) → Prop)
    (loc : ∀ i, Selection.Depends (U i) (E i))
    (small : ∀ i ∈ all, (U i).card ≤ d ^ p)
    (few : ∀ b, (all.filter fun i => b ∈ U i).card ≤ d ^ p)
    (risk : ∀ i ∈ all, D.law.prob (E i) * (d : ℝ) ^ (2 * p + 2) ≤ 1) :
    ∃ f : P → A, 0 < D.law.mass f ∧ ∀ i ∈ all, ¬ E i f := by
  obtain ⟨w, nn, lt, product⟩ := localRisk_bound (d ^ (2 * p))
  refine D.simultaneous all U E loc (d ^ (2 * p)) nn lt ?_ ?_
  · intro i hi
    rw [two_mul, pow_add]
    exact (dependency_size all U (q := d ^ p) few i).trans
      (Nat.mul_le_mul_right _ (small i hi))
  · intro i hi
    have large : (4 : ℝ) ≤ d := by exact_mod_cast hd
    have dp : (0 : ℝ) < d := by linarith only [large]
    have one : 1 ≤ (d : ℝ) ^ (2 * p) := one_le_pow₀ (by linarith only [large])
    refine le_trans ?_ product
    calc
      _ ≤ 1 / (d : ℝ) ^ (2 * p + 2) := (le_div_iff₀ (by positivity)).mpr (risk i hi)
      _ ≤ localRisk (d ^ (2 * p)) := by
        unfold localRisk
        rw [Nat.cast_pow, pow_add]
        apply one_div_le_one_div_of_le (by positivity)
        have sq := pow_le_pow_left₀ (by norm_num) large 2
        linarith only [one, mul_le_mul_of_nonneg_left sq (zero_le_one.trans one)]

end TotalColoring.Restore

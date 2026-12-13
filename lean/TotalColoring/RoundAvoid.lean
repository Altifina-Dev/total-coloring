import TotalColoring.DivideLocal

/-! A polynomial risk bound for tests reading a bounded number of signs,
with the same polynomial bound on the number of readers per sign. -/

namespace TotalColoring.Round

open Finset

theorem avoid (p : ℕ) {d : ℕ} (hd : 4 ≤ d)
    {I P : Type} [DecidableEq I] [Fintype P] [DecidableEq P]
    (D : Selection.Source P Bool) (all : Finset I) (U : I → Finset P)
    (E : I → (P → Bool) → Prop)
    (loc : ∀ i, Selection.Depends (U i) (E i))
    (small : ∀ i ∈ all, (U i).card ≤ d ^ p)
    (few : ∀ b, (all.filter fun i => b ∈ U i).card ≤ d ^ p)
    (risk : ∀ i ∈ all, D.law.prob (E i) * (d : ℝ) ^ (2 * p + 2) ≤ 1) :
    ∃ f : P → Bool, ∀ i ∈ all, ¬ E i f := by
  have large : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have pos : (0 : ℝ) < d := by linarith
  let q := (d : ℝ) ^ p
  let w := 1 / (q * q * d)
  let c := q * w
  have one : 1 ≤ q := one_le_pow₀ (by linarith)
  have qp : 0 < q := zero_lt_one.trans_le one
  have wn : 0 ≤ w := by unfold w; positivity
  have cn : 0 ≤ c := mul_nonneg qp.le wn
  have mass : q * c = 1 / d := by
    unfold c w
    field_simp
  have low : 1 / (d : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) large
  have half : w ≤ 1 / 2 := by
    have a : w ≤ c := le_mul_of_one_le_left wn one
    have b : c ≤ q * c := le_mul_of_one_le_left cn one
    linarith only [a, b, mass, low]
  refine Divide.weighted_avoidance D all U E (fun _ => w) c (fun _ => ⟨wn, half⟩) loc ?_ ?_
  · intro b
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by unfold q; exact_mod_cast few b) wn
  · intro i hi
    have bound : ((U i).card : ℝ) ≤ q := by unfold q; exact_mod_cast small i hi
    have charge := (mul_le_mul_of_nonneg_right bound cn).trans_eq mass
    calc
      _ ≤ 1 / (d : ℝ) ^ (2 * p + 2) :=
        (le_div_iff₀ (by positivity)).mpr (risk i hi)
      _ = w * (1 / d) := by
        unfold w q
        rw [show 2 * p + 2 = p + p + 1 + 1 by omega, pow_succ, pow_succ, pow_add,
          div_mul_div_comm, one_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ wn
        refine le_trans ?_ (Real.add_one_le_exp _)
        linarith only [charge, low]

end TotalColoring.Round

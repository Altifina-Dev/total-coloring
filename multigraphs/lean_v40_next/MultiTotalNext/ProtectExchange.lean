import MultiTotalNext.ProtectBlocks

/-! The second family of selections has a larger singleton budget
because a high vertex can have several lost working edges. -/

namespace MultiTotal.Protect

open Finset Real TotalColoring TotalColoring.Selection
open scoped Classical
noncomputable section

def exchangeError (M : ℝ) (d : ℕ) (sing : Prop) : ℝ := if sing then M*(log d)^2 else Split.err d

theorem exchange (M : ℝ) (mp : 12 ≤ M) (p : ℕ) (C : ℝ) (cp : 1 ≤ C) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ {I P A : Type} [DecidableEq I] [Fintype P]
      [DecidableEq P] [Fintype A] (D : Source P A) (J : Finset I) (U : I → Finset P)
      (w : I → P → A → ℝ) (sing : I → Prop) (m : I → ℝ),
      (∀ j ∈ J, (U j).card ≤ d^p) →
      (∀ i, (J.filter fun j => i ∈ U j).card ≤ d^p) →
      (∀ j ∈ J, ∀ i ∈ U j, ∀ a, 0 ≤ w j i a ∧ w j i a ≤ 2) →
      (∀ j ∈ J, mean D (w j) (U j) ≤ m j) →
      (∀ j ∈ J, m j ≤ if sing j then M*(log d)^2 else C*d) →
      ∃ f : P → A, 0 < D.law.mass f ∧
        ∀ j ∈ J, ∑ i ∈ U j, w j i (f i) ≤ m j + exchangeError M d (sing j) := by
  obtain ⟨d₁,one⟩ := singleton_budget (2*p+2)
  obtain ⟨d₂,many⟩ := Restore.tail_budget (2*p+2) (3*C) (by linarith)
  refine ⟨max 4 (max d₁ d₂),?_⟩
  intro d hd I P A _ _ _ _ D J U w sing m size affected wt avg cap
  obtain ⟨big,high⟩ := max_le_iff.mp hd
  obtain ⟨hi,hj⟩ := max_le_iff.mp high
  let E (j : I) (f : P → A) := m j + exchangeError M d (sing j) < ∑ i ∈ U j, w j i (f i)
  have loc (j : I) : Depends (U j) (E j) := by
    intro f g agree
    have eq : ∑ i ∈ U j, w j i (f i) = ∑ i ∈ U j, w j i (g i) := by
      exact sum_congr rfl fun i h => by rw [agree i h]
    unfold E
    rw [eq]
  have risk (j : I) (h : j ∈ J) : D.law.prob (E j)*(d:ℝ)^(2*p+2) ≤ 1 := by
    have cost := cap j h
    have bound {r : ℝ} (rn : 0 ≤ r) (rl : r ≤ 1) :=
      upper D (w j) (U j) (t := exchangeError M d (sing j)) rn rl (wt j h) (avg j h)
    by_cases small : sing j
    · rw [ite_eq_left small] at cost
      apply le_trans _ (one d hi)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans (bound (show (0:ℝ) ≤ 1/6 by norm_num) (by norm_num))
      apply exp_le_exp.mpr
      rw [exchangeError,ite_eq_left small]
      linarith only [cost,mul_le_mul_of_nonneg_right mp (sq_nonneg (log d))]
    · rw [ite_eq_right small] at cost
      obtain ⟨r,rn,rl,est⟩ := many d hj
      apply le_trans _ est
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans (bound rn rl)
      apply exp_le_exp.mpr
      rw [exchangeError,ite_eq_right small]
      nlinarith only [mul_le_mul_of_nonneg_left cost (sq_nonneg r)]
  obtain ⟨f,pos,ok⟩ := Restore.avoid p big D J U E loc size affected risk
  exact ⟨f,pos,fun j h => le_of_not_gt (ok j h)⟩

variable {I E : Type} [Fintype I] [Fintype E] {q : I → ℕ} {S : I → Finset E}

namespace Blocks

omit [Fintype I] in
theorem weighted_cost {rate : ℝ} (B : Blocks S q rate) {price : I → ℝ}
    (fee : ∀ i, 1/((B.pool i).card:ℝ) ≤ price i.1) (pos : ∀ i, 0 ≤ price i) (T : Finset I) (w : I → E → ℝ)
    (nn : ∀ i ∈ T, ∀ e, 0 ≤ w i e) :
    mean B.law (fun z e => w z.1 e) (slots q T) ≤ ∑ i ∈ T, price i * ∑ e ∈ S i, w i e := by
  rw [mean, slots, sum_sigma]
  apply sum_le_sum
  intro i hi
  let U (a : Fin (q i)) := B.pool ⟨i,a⟩
  have sep : (↑(univ : Finset (Fin (q i))) : Set (Fin (q i))).PairwiseDisjoint U :=
    fun a _ b _ diff => B.sep i a b diff
  have sub : univ.biUnion U ⊆ S i := by
    intro e he
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
    exact B.sub ⟨i,a⟩ ha
  have enlarge := sum_le_sum_of_subset_of_nonneg (f := w i) sub (fun e _ _ => nn i hi e)
  apply le_trans _ (mul_le_mul_of_nonneg_left enlarge (pos i))
  rw [sum_biUnion sep,mul_sum]
  refine sum_le_sum fun a _ => ?_
  simp only [law,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [mul_sum]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (fee ⟨i,a⟩) (nn i hi e)

end Blocks

end
end MultiTotal.Protect

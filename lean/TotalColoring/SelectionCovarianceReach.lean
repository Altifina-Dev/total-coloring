import TotalColoring.SelectionCovarianceOpen

/-!
# Weighted bounds for reaching a colour through conflicts

Track all vertices already required to be open. A repeated vertex costs
one rather than a new opening probability. There are at most as many such
choices as previous positions in the walk. The first entry into a new
colour is necessarily a fresh vertex, so its small weight is retained.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P A Ω : Type*}

theorem Law.finite_cover (μ : Law Ω) (E : Ω → Prop) (s : Finset P) (F : P → Ω → Prop)
    (h : ∀ x, E x → ∃ p ∈ s, F p x) :
    μ.prob E ≤ ∑ p ∈ s, μ.prob (F p) := by
  classical
  unfold prob
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  have hn (p : P) : 0 ≤ (if F p x then μ.mass x else 0) := by
    split
    · exact μ.nonneg x hx
    · exact le_rfl
  by_cases he : E x
  · obtain ⟨p, hp, hf⟩ := h x he
    have hu := single_le_sum (f := fun p => if F p x then μ.mass x else 0)
      (fun p _ => hn p) hp
    simpa only [he, hf, ite_true] using hu
  · simp only [he, ite_false]
    exact sum_nonneg fun p _ => hn p

namespace Schedule

variable (S : Schedule P A)

/-- A walk from p to the target, with every earlier vertex in B still
required to be open. -/
def reach (V B : Finset P) (p : P) (k : ℕ) (z : Copies P A) : Prop :=
  (∀ q ∈ B, S.either z q) ∧ ∃ q ∈ V, Link S.adj (S.either z) k p q

variable [DecidableEq P]

theorem reach_step (V B : Finset P) (p : P) (k : ℕ) (hp : p ∉ V)
    (z : Copies P A) (hz : S.reach V B p (k + 1) z) :
    ∃ q ∈ S.adj p, S.reach V (insert q B) q k z := by
  obtain ⟨hb, r, hr, h⟩ := hz
  cases h with
  | here => exact False.elim (hp hr)
  | @step _ _ q _ _ hq hqr =>
    refine ⟨q, hq, ?_, r, hr, hqr⟩
    intro z' hz'
    rcases mem_insert.mp hz' with h | h
    · exact h.symm ▸ hqr.source
    · exact hb z' h

end Schedule

variable [DecidableEq P]

def nextWeight (w : P → ℝ) (B : Finset P) (q : P) : ℝ := if q ∈ B then 1 else w q

theorem prod_next (w : P → ℝ) (B : Finset P) (q : P) :
    ∏ z ∈ insert q B, w z = (∏ z ∈ B, w z) * nextWeight w B q := by
  by_cases h : q ∈ B
  · rw [insert_eq_of_mem h]; simp [nextWeight, h]
  · rw [prod_insert h]; simp [nextWeight, h, mul_comm]

theorem sum_next (w : P → ℝ) (hw : ∀ q, 0 ≤ w q) (B U : Finset P) :
    ∑ q ∈ U, nextWeight w B q ≤ (B.card : ℝ) + ∑ q ∈ U, w q := by
  calc
    _ ≤ ∑ q ∈ U, ((if q ∈ B then (1 : ℝ) else 0) + w q) := by
      apply sum_le_sum
      intro q _
      by_cases h : q ∈ B <;> simp [nextWeight, h, hw q]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter]
      refine add_le_add ?_ le_rfl
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)

namespace Source

variable [Fintype P] [Fintype A] (D : Source P A) (S : Schedule P A)
  (w : P → ℝ) (hw : ∀ p, 2 * D.openRate S p ≤ w p)

omit [Fintype P] [DecidableEq P] in
include hw in
theorem weight_nonneg (p : P) : 0 ≤ w p :=
  (D.pair_bounds S p).1.trans ((D.pair_bounds S p).2.trans (hw p))

include hw in
theorem reach_bound (V T : Finset P) (hV : V ⊆ T)
    {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (load : ∀ p, ∑ q ∈ S.adj p, w q ≤ d)
    (cross : ∀ p ∉ T, ∑ q ∈ S.adj p ∩ T, w q ≤ c)
    (K k : ℕ) (B : Finset P) (p : P) (hB : Disjoint B T) (hp : p ∈ B)
    (hsize : B.card + k ≤ K) :
    D.copies.prob (S.reach V B p k) ≤ (∏ q ∈ B, w q) * c * (1 + K + d) ^ k := by
  have hw₀ := D.weight_nonneg S w hw
  let C : ℝ := 1 + K + d
  have hC : 1 ≤ C := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) K]
  induction k generalizing B p with
  | zero =>
    have he : S.reach V B p 0 = (fun _ => False) := by
      funext z
      apply propext
      simp only [iff_false]
      rintro ⟨_, r, hr, h⟩
      cases h with
      | here => exact disjoint_left.mp hB hp (hV hr)
    rw [he]
    simp only [Law.prob, ite_false, sum_const_zero, pow_zero, mul_one]
    exact mul_nonneg (prod_nonneg fun q _ => hw₀ q) hc
  | succ k ih =>
    let W := ∏ q ∈ B, w q
    have hW : 0 ≤ W := prod_nonneg fun q _ => hw₀ q
    have hpow : 1 ≤ C ^ k := one_le_pow₀ hC
    have hpow₀ : 0 ≤ C ^ k := zero_le_one.trans hpow
    have hpt := disjoint_left.mp hB hp
    have h₀ : 0 ≤ W * c * C ^ k := by positivity
    calc
      _ ≤ ∑ q ∈ S.adj p, D.copies.prob (S.reach V (insert q B) q k) :=
        D.copies.finite_cover _ _ _ (S.reach_step V B p k (fun h => hpt (hV h)))
      _ ≤ ∑ q ∈ S.adj p, (W * (if q ∈ T then w q else 0) +
            (W * c * C ^ k) * nextWeight w B q) := by
        apply sum_le_sum
        intro q _
        by_cases hq : q ∈ T
        · have hb : q ∉ B := fun h => disjoint_left.mp hB h hq
          rw [ite_eq_left hq]
          refine le_trans (D.copies.prob_mono (F := fun z => ∀ r ∈ insert q B,
            S.either z r) (fun _ h => h.1)) ?_
          refine le_trans (D.all_open_le S _ w hw) ?_
          rw [prod_next, nextWeight, ite_eq_right hb]
          exact le_add_of_nonneg_right (mul_nonneg h₀ (hw₀ q))
        · rw [ite_eq_right hq, mul_zero, zero_add]
          have hu := ih (insert q B) q (disjoint_insert_left.mpr ⟨hq, hB⟩)
            (mem_insert_self _ _) (by have := card_insert_le q B; omega)
          rw [prod_next] at hu
          refine hu.trans (le_of_eq ?_)
          unfold W C
          ring
      _ ≤ W * c + (W * c * C ^ k) * ((K : ℝ) + d) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, filter_mem_eq_inter]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (cross p hpt) hW
        · exact mul_le_mul_of_nonneg_left ((sum_next w hw₀ B _).trans
            (add_le_add (Nat.cast_le.mpr (by omega)) (load p))) h₀
      _ ≤ W * c * C ^ k + (W * c * C ^ k) * ((K : ℝ) + d) := by
        have h := mul_le_mul_of_nonneg_left hpow (mul_nonneg hW hc)
        linarith only [h]
      _ = _ := by rw [pow_succ]; unfold C W; ring

include hw in
/-- The probability of reaching a family of paths in a fixed colour. The
first term accounts for a starting path already in that colour. -/
theorem colour_covariance (U V T : Finset P) (hV : V ⊆ T)
    {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (load : ∀ p, ∑ q ∈ S.adj p, w q ≤ d)
    (cross : ∀ p ∉ T, ∑ q ∈ S.adj p ∩ T, w q ≤ c) (n : ℕ) :
    |D.law.prob (fun x => S.vacant n U x ∧ S.vacant n V x) -
      D.law.prob (S.vacant n U) * D.law.prob (S.vacant n V)| ≤
      (∑ p ∈ U ∩ T, w p) + (∑ p ∈ U, w p) * c * (1 + ((4 * n + 1 : ℕ) : ℝ) + d) ^ (4 * n) := by
  let k := 4 * n
  let C : ℝ := 1 + ((k + 1 : ℕ) : ℝ) + d
  have hC : 0 ≤ C := by unfold C; positivity
  have hw₀ := D.weight_nonneg S w hw
  refine le_trans (D.vacancy_covariance S n U V) ?_
  calc
    _ ≤ ∑ p ∈ U, D.copies.prob (S.reach V {p} p k) := by
      apply Law.finite_cover
      rintro z ⟨p, hp, q, hq, hpq⟩
      exact ⟨p, hp, by simpa using hpq.source, q, hq, hpq⟩
    _ ≤ ∑ p ∈ U, ((if p ∈ T then w p else 0) + w p * c * C ^ k) := by
      apply sum_le_sum
      intro p _
      by_cases hp : p ∈ T
      · rw [ite_eq_left hp]
        refine le_trans (D.copies.prob_mono (F := fun z => ∀ r ∈ ({p} : Finset P),
          S.either z r) (fun _ h => h.1)) ?_
        refine le_trans (D.all_open_le S _ w hw) ?_
        rw [prod_singleton]
        exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (hw₀ p) hc) (pow_nonneg hC k))
      · rw [ite_eq_right hp, zero_add]
        have h := D.reach_bound S w hw V T hV hd hc load cross (k + 1) k {p} p
          (by simp [hp]) (by simp) (by simp [Nat.add_comm])
        rw [prod_singleton] at h
        exact h
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, ← sum_mul, ← sum_mul]

end Source

end

end TotalColoring.Selection

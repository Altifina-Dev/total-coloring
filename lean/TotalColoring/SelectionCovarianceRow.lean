import TotalColoring.SelectionCovarianceGraph

/-!
# Total covariance over a row of combined vacancy indicators

Count the families containing each possible last path of an open walk,
then sum the walk bounds. This gives a linear-in-degree estimate even
when the graph has arbitrarily many vertices.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P A V C : Type*}

namespace Source

variable [Fintype P] [DecidableEq P] [Fintype A]
  (D : Source P A) (S : Schedule P A) (w : P → ℝ)
  (hw : ∀ p, 2 * D.openRate S p ≤ w p)

include hw in
theorem reach_sum (Y : Finset V) (T : V → Finset P) {d L : ℝ} (hd : 0 ≤ d) (hL : 0 ≤ L)
    (load : ∀ p, ∑ q ∈ S.adj p, w q ≤ d)
    (hits : ∀ p, ((Y.filter (fun y => p ∈ T y)).card : ℝ) ≤ L)
    (K k : ℕ) (B : Finset P) (p : P) (hsize : B.card + k ≤ K) :
    ∑ y ∈ Y, D.copies.prob (S.reach (T y) B p k) ≤
      (∏ q ∈ B, w q) * L * (1 + K + d) ^ k := by
  let C₀ : ℝ := 1 + K + d
  have hw₀ := D.weight_nonneg S w hw
  have hc : 1 ≤ C₀ := by unfold C₀; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hit (B : Finset P) (p : P) :
      ∑ y ∈ Y, (if p ∈ T y then ∏ q ∈ B, w q else 0) ≤ (∏ q ∈ B, w q) * L := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hits p) (prod_nonneg fun q _ => hw₀ q)
  have pay (y : V) (B : Finset P) (p : P) (k : ℕ) :
      D.copies.prob (S.reach (T y) B p k) ≤ ∏ q ∈ B, w q :=
    le_trans (D.copies.prob_mono (fun _ hz => hz.1)) (D.all_open_le S B w hw)
  induction k generalizing B p with
  | zero =>
    rw [pow_zero, mul_one]
    refine le_trans (sum_le_sum ?_) (hit B p)
    intro y _
    by_cases h : p ∈ T y
    · rw [ite_eq_left h]; exact pay _ _ _ _
    · have he : S.reach (T y) B p 0 = (fun _ => False) := by
        funext z
        apply propext
        simp only [iff_false]
        rintro ⟨_, q, hq, hpq⟩
        cases hpq
        exact h hq
      simp [he, h, Law.prob]
  | succ k ih =>
    let W := ∏ q ∈ B, w q
    have hW : 0 ≤ W := prod_nonneg fun q _ => hw₀ q
    have hpow : 1 ≤ C₀ ^ k := one_le_pow₀ hc
    have hpow₀ : 0 ≤ C₀ ^ k := zero_le_one.trans hpow
    have hbase : 0 ≤ W * L * C₀ ^ k := by positivity
    calc
      _ ≤ ∑ y ∈ Y, ((if p ∈ T y then W else 0) +
            ∑ q ∈ S.adj p, D.copies.prob (S.reach (T y) (insert q B) q k)) := by
        apply sum_le_sum
        intro y _
        by_cases h : p ∈ T y
        · rw [ite_eq_left h]
          exact (pay _ _ _ _).trans (le_add_of_nonneg_right
            (sum_nonneg fun _ _ => D.copies.prob_nonneg _))
        · rw [ite_eq_right h, zero_add]
          exact D.copies.finite_cover _ _ _ (S.reach_step (T y) B p k h)
      _ ≤ W * L + ∑ q ∈ S.adj p, (W * L * C₀ ^ k) * nextWeight w B q := by
        rw [sum_add_distrib, sum_comm (s := Y) (t := S.adj p)]
        refine add_le_add (hit B p) (sum_le_sum ?_)
        intro q _
        have hu := ih (insert q B) q (by have := card_insert_le q B; omega)
        rw [prod_next] at hu
        refine hu.trans (le_of_eq ?_)
        unfold W C₀
        ring
      _ ≤ W * L * C₀ ^ k + (W * L * C₀ ^ k) * ((K : ℝ) + d) := by
        rw [← mul_sum]
        apply add_le_add
        · simpa using mul_le_mul_of_nonneg_left hpow (mul_nonneg hW hL)
        · exact mul_le_mul_of_nonneg_left ((sum_next w hw₀ B _).trans
            (add_le_add (Nat.cast_le.mpr (by omega)) (load p))) hbase
      _ = _ := by rw [pow_succ]; unfold C₀ W; ring

include hw in
theorem covariance_sum (U : Finset P) (Y : Finset V) (T : V → Finset P) {d L : ℝ}
    (hd : 0 ≤ d) (hL : 0 ≤ L) (load : ∀ p, ∑ q ∈ S.adj p, w q ≤ d)
    (hits : ∀ p, ((Y.filter (fun y => p ∈ T y)).card : ℝ) ≤ L) (n : ℕ) :
    ∑ y ∈ Y, |D.law.prob (fun x => S.vacant n U x ∧ S.vacant n (T y) x) -
      D.law.prob (S.vacant n U) * D.law.prob (S.vacant n (T y))| ≤
      (∑ p ∈ U, w p) * L * (1 + ((4 * n + 1 : ℕ) : ℝ) + d) ^ (4 * n) := by
  let k := 4 * n
  calc
    _ ≤ ∑ y ∈ Y, ∑ p ∈ U, D.copies.prob (S.reach (T y) {p} p k) := by
      apply sum_le_sum
      intro y _
      refine le_trans (D.vacancy_covariance S n U (T y)) (D.copies.finite_cover _ _ _ ?_)
      rintro z ⟨p, hp, q, hq, hpq⟩
      exact ⟨p, hp, by simpa using hpq.source, q, hq, hpq⟩
    _ ≤ _ := by
      rw [sum_comm, sum_mul, sum_mul]
      apply sum_le_sum
      intro p _
      have h := D.reach_sum S w hw Y T hd hL load hits (k + 1) k {p} p
        (by simp [Nat.add_comm])
      rw [prod_singleton] at h
      exact h

end Source

namespace Incidence

variable (I : Incidence P V C) [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]

def observed (x : V) (c : C) := I.incident x ∪ I.nearby x c

theorem observed_count (Y : Finset V) (c : C) {Δ : ℝ} (hΔ : 2 ≤ Δ)
    (hclosed : ∀ x, ((I.closed x).card : ℝ) ≤ Δ + 1)
    (hrefl : ∀ y ∈ Y, y ∈ I.closed y)
    (hsymm : ∀ y ∈ Y, ∀ z ∈ I.closed y, y ∈ I.closed z) (p : P) :
    ((Y.filter (fun y => p ∈ I.observed y c)).card : ℝ) ≤ 3 * Δ := by
  let R := Y.filter (fun y => p ∈ I.observed y c)
  have hc : ∀ y ∈ R, ∃ z ∈ I.ends p, y ∈ I.closed z := by
    intro y hy
    obtain ⟨hY, hp⟩ := mem_filter.mp hy
    rcases mem_union.mp hp with hi | hn
    · exact ⟨y, (mem_filter.mp hi).2, hrefl y hY⟩
    · obtain ⟨z, hz, he⟩ := (mem_filter.mp hn).2
      exact ⟨z, he, hsymm y hY z hz⟩
  have hr := row_cover R (I.ends p) I.closed (fun _ => (1 : ℝ)) (by simp) hc
    (u := Δ + 1) (fun z _ => by simpa using hclosed z)
  have hp : ((I.ends p).card : ℝ) ≤ 2 := by exact_mod_cast I.pair p
  simp only [sum_const, nsmul_eq_mul, mul_one] at hr
  change (R.card : ℝ) ≤ 3 * Δ
  linarith only [hr, hΔ, mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ Δ + 1)]

theorem observed_mass [Fintype C] (w : P → ℝ) (hw : ∀ p, 0 ≤ w p)
    {Λ Δ : ℝ} (hΛ : 0 ≤ Λ) (hΔ : 2 ≤ Δ)
    (hr : (Fintype.card C : ℝ) ≤ Δ) (hclosed : ∀ x, ((I.closed x).card : ℝ) ≤ Δ + 1)
    (hrow : ∀ x c, ∑ p ∈ I.row x c, w p ≤ 2 * Λ / Δ) (x : V) (c : C) :
    ∑ p ∈ I.observed x c, w p ≤ 5 * Λ := by
  have hΔ₀ : 0 < Δ := by linarith
  have hu : 0 ≤ 2 * Λ / Δ := by positivity
  have h₁ := (I.incident_mass w hw hrow x).trans (mul_le_mul_of_nonneg_right hr hu)
  have h₂ := (I.nearby_mass w hw hrow x c).trans (mul_le_mul_of_nonneg_right (hclosed x) hu)
  have h₃ : 0 ≤ ∑ q ∈ I.incident x ∩ I.nearby x c, w q := sum_nonneg fun q _ => hw q
  unfold observed
  calc
    _ ≤ (Δ + (Δ + 1)) * (2 * Λ / Δ) := by
      linarith only [h₁, h₂, h₃, sum_union_inter (s₁ := I.incident x)
        (s₂ := I.nearby x c) (f := w)]
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hΔ₀).mpr
      linarith only [mul_le_mul_of_nonneg_right hΔ hΛ]

/-- Summing absolute covariances of the combined vacancies over all
tested vertices costs only a factor linear in Δ. -/
theorem vacancy_row [Fintype C] [Fintype A]
    (D : Source P A) (S : Schedule P A) (hs : I.respects S)
    (rate : P → ℝ) (hrate : ∀ p, D.openRate S p ≤ rate p) {Λ Δ : ℝ}
    (hΛ : 0 ≤ Λ) (hΔ : 2 ≤ Δ) (hr : (Fintype.card C : ℝ) ≤ Δ)
    (hclosed : ∀ x, ((I.closed x).card : ℝ) ≤ Δ + 1)
    (hrow : ∀ x c, ∑ p ∈ I.row x c, rate p ≤ Λ / Δ)
    (Y : Finset V) (hrefl : ∀ y ∈ Y, y ∈ I.closed y)
    (hsymm : ∀ y ∈ Y, ∀ z ∈ I.closed y, y ∈ I.closed z)
    (n : ℕ) (x : V) (c : C) :
    ∑ y ∈ Y, |D.law.prob (fun z => S.vacant n (I.observed x c) z ∧
        S.vacant n (I.observed y c) z) -
      D.law.prob (S.vacant n (I.observed x c)) * D.law.prob (S.vacant n (I.observed y c))| ≤
      15 * Λ * Δ * (4 * n + 2 + 10 * Λ) ^ (4 * n) := by
  let w (p : P) := 2 * rate p
  have hw (p : P) : 2 * D.openRate S p ≤ w p :=
    mul_le_mul_of_nonneg_left (hrate p) (by norm_num)
  have hw₀ := D.weight_nonneg S w hw
  have hΔ₀ : 0 < Δ := by linarith only [hΔ]
  have hu : 0 ≤ 2 * Λ / Δ := by positivity
  have hrow' (y : V) (a : C) : ∑ p ∈ I.row y a, w p ≤ 2 * Λ / Δ := by
    unfold w
    rw [← mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hrow y a) (by norm_num)
  have load (p : P) : ∑ q ∈ S.adj p, w q ≤ 10 * Λ := by
    refine le_trans (I.conflict_mass S hs w hw₀ hu hrow' hΔ hr hclosed p) (le_of_eq ?_)
    field_simp
    ring
  have hroot := I.observed_mass w hw₀ hΛ hΔ hr hclosed hrow' x c
  have hh := D.covariance_sum S w hw (I.observed x c) Y (fun y => I.observed y c)
    (by positivity) (show 0 ≤ 3 * Δ by positivity) load
    (I.observed_count Y c hΔ hclosed hrefl hsymm) n
  refine hh.trans ?_
  calc
    _ ≤ (5 * Λ) * (3 * Δ) * (1 + ((4 * n + 1 : ℕ) : ℝ) + 10 * Λ) ^ (4 * n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hroot (by positivity)) (by positivity)
    _ = _ := by push_cast; ring

end Incidence

end

end TotalColoring.Selection

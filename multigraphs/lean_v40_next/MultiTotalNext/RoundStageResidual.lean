import MultiTotalNext.RoundStage

/-! Degrees and induced counts after one stage. Only the chosen named
matchings disappear, so temporary trimmings remain available. -/

namespace MultiTotal.Stage

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E] {G : Graph V E}
    {A : Finset E} {T : Finset (Finset V)} {d N j t k r : ℕ} {γ g : ℝ} {M : Fin r → Finset E}
    (h : Picked G A T d N j t r γ M)

include h

theorem Picked.subset : univ.biUnion M ⊆ A := by
  intro e he
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
  exact (h.good i).1 hi

theorem Picked.degrees (cap : r ≤ 2 ^ j) (reg : ∀ x, (G.star A x).card = t) (x) :
    (G.star (A \ univ.biUnion M) x).card = t - r + Round.missed G M x := by
  have pair : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (fun i => G.star (M i) x) :=
    fun _ _ _ _ ne => (h.sep ne).mono (filter_subset _ _) (filter_subset _ _)
  have hits : (G.star (univ.biUnion M) x).card = ∑ i, (G.star (M i) x).card := by
    unfold Graph.star
    rw [filter_biUnion]
    exact card_biUnion pair
  have eq : (G.star (univ.biUnion M) x).card + Round.missed G M x = r := by
    have adjust : Round.missed G M x =
        ∑ i, if G.star (M i) x = ∅ then 1 else (0 : ℕ) := by
      simp [Round.missed]
      congr!
    rw [hits, adjust, ← sum_add_distrib]
    calc
      _ = ∑ _i : Fin r, 1 := by
        apply sum_congr rfl
        intro i _
        have le := (h.good i).2 x
        by_cases emp : G.star (M i) x = ∅
        · simp [emp]
        have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
        rw [ite_eq_right emp]
        omega
      _ = _ := by simp
  have balance := star_sub G h.subset x
  rw [reg] at balance
  obtain ⟨k, _, pos, _, lower, _, _⟩ := h.density
  have size := (Nat.le_mul_of_pos_right (2^j) pos).trans lower
  omega

theorem Picked.singleton (w : Width d j) (np : 0 < N) (cap : r ≤ 2 ^ j)
    (singles : ∀ x, {x} ∈ T) (x) : (Round.missed G M x : ℝ) ≤ 18 * err d := by
  have dev := (abs_le.mp (h.misses _ (singles x))).2
  rw [sum_singleton, card_singleton, Nat.cast_one, mul_one] at dev
  have small : (r : ℝ) / ((N * d : ℕ) : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (Nat.mul_pos np w.dp))).mpr
      (Nat.cast_le.mpr ((cap.trans w.small).trans (Nat.le_mul_of_pos_left d np)))
  have unit : 1 ≤ err d := by simpa [err] using err_mono w.dp
  linarith only [dev, small, unit]

omit h in
theorem rate_bounds {n : ℕ} (np : 0 < n) (kp : 0 < k) :
    0 ≤ rate n k ∧ rate n k ≤ 1 / (k : ℝ) ∧ rate n k ≤ 1 := by
  have one : 1 ≤ (n : ℝ) := by exact_mod_cast np
  have two : 1 ≤ (k : ℝ) := by exact_mod_cast kp
  have lo : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le
    (by norm_num) one |>.trans_eq (by norm_num))
  have hi : rate n k ≤ 1 / (k : ℝ) :=
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
  exact ⟨div_nonneg lo (by positivity), hi, hi.trans ((one_div_le_one_div_of_le
    (by norm_num) two).trans_eq (by norm_num))⟩

theorem Picked.remaining (reg : ∀ x, (G.star A x).card = t) (gap : Gap G A t (N*d) g)
    (np : 0 < N * d) (full : r = 2 ^ j) :
    ∃ k : ℕ, 0 < k ∧ γ * ticks d / 3 ≤ k ∧ 2 ^ j * k ≤ t ∧ t < 2 ^ j * (k + 2) ∧
      ∀ S : Finset V, S.card ≤ N * d → 2 * Factor.count G (A \ univ.biUnion M) S ≤
        ((1 - rate (N*d) k) * (1 - g) * t + 2 * rate (N*d) k * r +
          14 * Real.sqrt N * (d : ℝ) ^ ((7 : ℝ) / 8)) * S.card := by
  obtain ⟨k, H, kp, low, lo, hi, sub, rh, good⟩ := h.density
  refine ⟨k, kp, low, lo, hi, fun S hs => ?_⟩
  have trim (x) : (G.star (A \ H) x).card ≤ 2 * r := by
    have eq := star_sub G sub x
    rw [rh, reg] at eq
    rw [Nat.mul_add] at hi
    omega
  have cost := count_cap G (A \ H) S (fun x _ => trim x)
  push_cast at cost
  have pair := count_sub G sub S
  have remain := count_sub G h.subset S
  have dev := (abs_le.mp (good full S hs)).1
  obtain ⟨an, _, al⟩ := rate_bounds np kp
  have budget := mul_le_mul_of_nonneg_left cost an
  have parent := mul_le_mul_of_nonneg_left (gap S hs) (sub_nonneg.mpr al)
  have charge := congrArg (fun z => rate (N*d) k * z) pair
  linarith only [budget, parent, charge, remain, dev]

end
end MultiTotal.Stage

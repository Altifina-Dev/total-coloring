import MultiTotal.OddCliqueColor

/-!
# Sharpness and the multiplicity-three obstruction

The order parameter can be chosen uniformly for every positive multiplicity
and any prescribed lower bound on the degree.
-/

namespace MultiTotal.OddClique

theorem arbitrarily_large {r : ℕ} (hr : 0 < r) (D : ℕ) :
    ∃ s : ℕ, 0 < s ∧ (graph s r).mu = r ∧ D ≤ (graph s r).delta ∧
      (graph s r).index = (graph s r).delta + r ∧
      (graph s r).chi = (graph s r).delta + r := by
  let s := D + 1
  have hs : 0 < s := Nat.succ_pos _
  refine ⟨s, hs, mu hs r, ?_, ?_, chi hs hr⟩
  · rw [delta]
    have h := Nat.mul_le_mul_right s (show 1 ≤ 2 * r by omega)
    rw [Nat.one_mul] at h
    exact (Nat.le_succ D).trans h
  · rw [index hs hr, delta]
    ring

/-- The additive two in Theorem 1.3 is attained at arbitrarily large degrees. -/
theorem sharp_two (D : ℕ) :
    ∃ s : ℕ, (graph s 2).mu = 2 ∧ D ≤ (graph s 2).delta ∧
      (graph s 2).chi = (graph s 2).delta + 2 := by
  obtain ⟨s, _, hm, hd, _, hc⟩ := arbitrarily_large (r := 2) (by decide) D
  exact ⟨s, hm, hd, hc⟩

/-- Every fixed multiplicity at least four attains the bound of Theorem 1.4. -/
theorem sharp_higher {r : ℕ} (hr : 4 ≤ r) (D : ℕ) :
    ∃ s : ℕ, (graph s r).mu = r ∧ D ≤ (graph s r).delta ∧
      (graph s r).chi = (graph s r).delta + max 4 (graph s r).mu := by
  obtain ⟨s, _, hm, hd, _, hc⟩ := arbitrarily_large (r := r) (by omega) D
  refine ⟨s, hm, hd, ?_⟩
  rw [hm, max_eq_right hr, hc]

theorem obstruction_three (D : ℕ) :
    ∃ s : ℕ, (graph s 3).mu = 3 ∧ D ≤ (graph s 3).delta ∧
      (graph s 3).delta + 2 < (graph s 3).chi := by
  obtain ⟨s, _, hm, hd, _, hc⟩ := arbitrarily_large (r := 3) (by decide) D
  exact ⟨s, hm, hd, by omega⟩

/-- Increasing the multiplicity cap in Theorem 1.3 to three is impossible. -/
theorem no_threshold_three :
    ¬ ∃ D : ℕ, ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      G.mu ≤ 3 → D ≤ G.delta → G.chi ≤ G.delta + 2 := by
  rintro ⟨D, bound⟩
  obtain ⟨s, hm, hd, fail⟩ := obstruction_three D
  exact (not_le.mpr fail) (bound (graph s 3) hm.le hd)

end MultiTotal.OddClique

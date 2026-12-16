import MultiStages.Tests

/-!
# Vertex and part tests for the first protection choices

The weight of a set charges both ends of each selected name that lie
in the set. For a small part, the fee bound charges each boundary name
at most twice, even if it is eligible at both ends.
-/

namespace MultiTotal.Protect

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype V] [Fintype E] [Fintype I] {G : Graph V E}
    {S : I → Finset V} {d N p : ℕ} {C η : ℝ}

omit [Fintype V] in
private theorem average_set (hd : 2 ≤ d) (reg : ∀ v, G.deg v = d)
    (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (T : Finset V) :
    (3 / (d : ℝ)) * (∑ x ∈ T, (fees G (fun i => G.boundary (S i)) x : ℝ)) ≤
      6 * T.card := by
  have dp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have bound : (∑ x ∈ T, (fees G (fun i => G.boundary (S i)) x : ℝ)) ≤
      T.card * (2 * (d : ℝ)) := by
    refine le_trans (sum_le_sum (g := fun _ => 2 * (d : ℝ)) (fun x _ => ?_)) ?_
    · exact_mod_cast fees_le sep reg x
    · rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 3 / (d : ℝ))).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ dp]
  exact le_of_eq (by ring)

theorem testable_singletons (hd : 2 ≤ d) (reg : ∀ v, G.deg v = d)
    (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (logs : 6 ≤ (Real.log d)^2) :
    Testable G S d 1 C (fun f => ∀ x, (f x : ℝ) ≤ 2 * (Real.log d)^2) := by
  refine testable_sets (fun x : V => {x}) (fun _ => True) (fun _ => 6) ?_ ?_ ?_ ?_ ?_
  · intro x
    rw [card_singleton, pow_one]
    omega
  · intro x
    have eq : (univ.filter fun j : V => x ∈ ({j} : Finset V)) = {x} := by
      ext j
      simp [eq_comm]
    rw [eq, card_singleton, pow_one]
    omega
  · intro x
    simpa using average_set hd reg sep {x}
  · simp
  · intro f h x
    have bound : (f x : ℝ) ≤ 6 + (Real.log d)^2 := by simpa [error] using h x
    linarith only [bound, logs]

variable [Fintype J]

theorem testable_exceptional (X : J → Finset V) (hd : 2 ≤ d) (reg : ∀ v, G.deg v = d)
    (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (hp : 1 ≤ p) (hc : 6 ≤ C)
    (size : ∀ j, (X j).card ≤ d)
    (load : ∀ x, (univ.filter fun j => x ∈ X j).card ≤ d^p) :
    Testable G S d p C (fun f => ∀ j, ∑ x ∈ X j, (f x : ℝ) ≤ 6 * (X j).card + err d) := by
  refine testable_sets X (fun _ => False) (fun j => 6 * (X j).card)
    ?_ load (fun j => average_set hd reg sep (X j)) ?_ ?_
  · intro j
    exact (size j).trans ((pow_one d).symm.trans_le (Nat.pow_le_pow_right (by omega) hp))
  · intro j
    simp only [ite_false]
    exact mul_le_mul hc (Nat.cast_le.mpr (size j)) (by positivity) (by linarith only [hc])
  · intro f h j
    simpa [error] using h j

theorem testable_padding (P : J → Finset V) (small : J → Prop)
    (hd : 2 ≤ d) (reg : ∀ v, G.deg v = d)
    (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hc : 6 * ((N : ℝ) + 2) ≤ C) (he : err d ≤ d) (hη : η ≤ 1)
    (dis : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (compat : ∀ j i, P j = S i ∨ Disjoint (P j) (S i))
    (size : ∀ j, (P j).card ≤ (N + 2) * d)
    (cap : (N + 2) * d ≤ d ^ 2)
    (cut : ∀ j, small j → ((G.boundary (P j)).card : ℝ) ≤ η * d ^ 2) :
    Testable G S d 2 C (fun f => ∀ j, ∑ x ∈ P j, (f x : ℝ) ≤
      if small j then 6 * η * d + err d else 7 * ((N : ℝ) + 2) * d) := by
  let m (j) := if small j then 6 * η * d else 6 * ((N : ℝ) + 2) * d
  have dp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine testable_sets P (fun _ => False) m (fun j => (size j).trans cap) ?_ ?_ ?_ ?_
  · intro x
    have one : (univ.filter fun j => x ∈ P j).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra ne
      exact disjoint_left.mp (dis i j ne) (mem_filter.mp hi).2 (mem_filter.mp hj).2
    exact one.trans (Nat.one_le_pow _ _ (by omega))
  · intro j
    unfold m
    split
    next hj =>
      have bound : (∑ x ∈ P j, (fees G (fun i => G.boundary (S i)) x : ℝ)) ≤
          2 * (G.boundary (P j)).card := by exact_mod_cast fees_part sep G (compat j)
      have total := bound.trans (mul_le_mul_of_nonneg_left (cut j hj) (by norm_num))
      refine (mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ 3 / (d : ℝ))).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ dp]
      exact le_of_eq (by ring)
    next =>
      have sz : ((P j).card : ℝ) ≤ (N + 2 : ℝ) * d := by exact_mod_cast size j
      rw [mul_assoc]
      exact (average_set hd reg sep (P j)).trans (mul_le_mul_of_nonneg_left sz (by norm_num))
  · intro j
    simp only [ite_false, m]
    split <;> apply mul_le_mul_of_nonneg_right _ dp.le
    · linarith only [hc, hη, Nat.cast_nonneg (α := ℝ) N]
    · exact hc
  · intro f h j
    have bound := h j
    by_cases hj : small j
    · simpa [m, hj, error] using bound
    · simp only [m, hj, error, ite_false] at bound ⊢
      linarith only [bound, he, dp, mul_nonneg (Nat.cast_nonneg (α := ℝ) N) dp.le]

end
end MultiTotal.Protect

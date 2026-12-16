import MultiStages.Tests

/-!
## Low and undersized neighborhood tests in Lemma 7.6, Step 1

At a low vertex outside the selected cores each incident edge is charged
at most once. At an undersized vertex both charges of a name come from
the boundary of its own core. Thus the respective means are at most
3 θ d and 12 θ₁ d for tests of order at most d.
-/

namespace MultiTotal.Protect

open Finset TotalColoring
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
    {G : Graph V E} {S : I → Finset V} {d : ℕ} {C θ : ℝ}

private theorem testable_bounded (T : J → Finset V) (hd : 2 ≤ d) {b q : ℝ}
    (nonneg : 0 ≤ b) (cap : 3 * b ≤ C) (finish : 3 * b * d + Split.err d ≤ q)
    (size : ∀ j, (T j).card ≤ d)
    (load : ∀ x, (univ.filter fun j => x ∈ T j).card ≤ d)
    (localBound : ∀ j, ∀ x ∈ T j, (fees G (fun i => G.boundary (S i)) x : ℝ) ≤ b * d) :
    Testable G S d 1 C (fun f => ∀ j, ∑ x ∈ T j, (f x : ℝ) ≤ q) := by
  refine testable_sets T (fun _ => False) (fun _ => 3 * b * d)
    (by simpa only [pow_one] using size) (by simpa only [pow_one] using load) ?_ ?_ ?_
  · intro j
    have dp : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have bound : (∑ x ∈ T j, (fees G (fun i => G.boundary (S i)) x : ℝ)) ≤ d * (b * d) := by
      refine (sum_le_sum (localBound j)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size j)) (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left bound (show 0 ≤ 3 / (d : ℝ) by positivity))
    rw [div_mul_eq_mul_div, div_le_iff₀ dp]
    exact le_of_eq (by ring)
  · intro j
    simpa only [↓reduceIte] using mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg d)
  · intro f h j
    exact (h j).trans (by simpa only [error, ↓reduceIte] using finish)

theorem testable_low (T : J → Finset V) (hd : 2 ≤ d)
    (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hC : 12 ≤ C) (nonneg : 0 ≤ θ) (small : θ ≤ 1) (budget : Split.err d ≤ θ * d)
    (size : ∀ j, (T j).card ≤ d)
    (load : ∀ x, (univ.filter fun j => x ∈ T j).card ≤ d)
    (away : ∀ j, ∀ x ∈ T j, ∀ i, x ∉ S i)
    (few : ∀ j, ∀ x ∈ T j, G.edgeTo (univ.biUnion S) x ≤ θ * d) :
    Testable G S d 1 C (fun f => ∀ j, ∑ x ∈ T j, (f x : ℝ) ≤ 4 * θ * d) := by
  refine testable_bounded T hd nonneg (by linarith only [hC, small])
    (by linarith only [budget]) size load ?_
  exact fun j x hx => fees_low sep (away j x hx) (few j x hx)

theorem testable_undersized (T : J → Finset V) (hd : 2 ≤ d)
    (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hC : 12 ≤ C) (nonneg : 0 ≤ θ) (small : θ ≤ 1) (budget : Split.err d ≤ θ * d)
    (size : ∀ j, (T j).card ≤ d)
    (load : ∀ x, (univ.filter fun j => x ∈ T j).card ≤ d)
    (inside : ∀ j, ∀ x ∈ T j, ∃ i, x ∈ S i)
    (boundary : ∀ i, ∀ x ∈ S i, ((G.star (G.boundary (S i)) x).card : ℝ) ≤ 2 * θ * d) :
    Testable G S d 1 C (fun f => ∀ j, ∑ x ∈ T j, (f x : ℝ) ≤ 13 * θ * d) := by
  refine testable_bounded T hd (b := 4 * θ) (by positivity) (by linarith only [hC, small])
    (by linarith only [budget]) size load ?_
  intro j x hx
  obtain ⟨i, hi⟩ := inside j x hx
  have two : (fees G (fun k => G.boundary (S k)) x : ℝ) ≤
      2 * ((G.star (G.boundary (S i)) x).card : ℝ) := by
    exact_mod_cast fees_inside sep G hi
  linarith only [two, boundary i x hi]

end
end MultiTotal.Protect

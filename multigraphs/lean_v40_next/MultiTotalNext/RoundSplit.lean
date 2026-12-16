import MultiTotalNext.RoundHost
import MultiTotalNext.RoundOdd

/-!
# Lemma 7.5 with both parity cases

The splitting threshold is uniform in the host, the tests, and the
incidence coloring. In the odd case choose the deleted matchings and
the vertical edges before the colors. For the restricted estimates,
apply Factors.restrict with Copies.local_copy at either layer.
-/

namespace MultiTotal.Factor

open Finset TotalColoring.EvenHost
open scoped Classical
noncomputable section

def Splits (I : Type) [DecidableEq I] {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (A : Finset E) (d N j : ℕ) (β : ℝ) :=
  ∀ lab : V → E → I, ∃ (R H : Finset E) (k h : ℕ), Factors G A R H lab d N j k h β

theorem split_host (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (j : ℕ) (hj : 2 ≤ j) (N : ℕ) (np : 0 < N) (β : ℝ) (bp : 0 < β) (le : β ≤ 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Graph V E), (∀ x, G.deg x = d) → G.mu ≤ 2 →
      (∀ U : Finset V, U.card ≤ N * d → 2 * ((G.inside U).card : ℝ) ≤ (1 - β) * d * U.card) →
      1 ≤ d ∧ (Even d → Splits I G univ d (N * d) j β) ∧
      (Odd d → ∀ T : Finset (Finset V),
        (∀ S ∈ T, (S.card : ℝ) ≤ 2002 * N * d) →
        (∀ x, (T.filter fun S => x ∈ S).card ≤ 2 * d) →
        (∀ x, (G.view univ).neighborFinset x ∈ T) →
        ∃ (M B : Finset E) (Z : Finset V), G.Matching M ∧ G.Matching B ∧ Disjoint M B ∧
          (∀ x, (G.star (M ∪ B) x).card = if x ∈ Z then 2 else 1) ∧
          (∀ S ∈ T, ((Z ∩ S).card : ℝ) ≤ 2003 * N * scale d) ∧
          (∀ S ∈ T, S.card ≤ d → ((Z ∩ S).card : ℝ) ≤ 2 * scale d) ∧
          (doubleHost G).mu ≤ 2 ∧
          (∀ x, ((doubleHost G).star (layers (univ \ (M ∪ B)) Z) x).card = d - 1) ∧
          Copies (doubleHost G) Prod.snd (layers (univ \ (M ∪ B)) Z) (layers univ ∅) ∧
          Splits I (doubleHost G) (layers (univ \ (M ∪ B)) Z) d (N * d) j β) := by
  obtain ⟨A, split⟩ := factors I j hj β N bp le (Nat.cast_pos.mpr np)
  obtain ⟨C, choose⟩ := remove_matchings N np β bp
  refine ⟨max 1 (max A C), ?_⟩
  intro d hd V E _ _ _ _ G reg mu gap
  obtain ⟨dp, large⟩ := max_le_iff.mp hd
  obtain ⟨da, dc⟩ := max_le_iff.mp large
  have cap : ((N * d : ℕ) : ℝ) ≤ (N : ℝ) * d := by rw [Nat.cast_mul]
  refine ⟨dp, ?_, ?_⟩
  · intro even lab
    apply split d da G univ lab reg even le_rfl (Nat.le_succ _) cap
    intro S hs
    rw [count, inter_univ]
    exact (gap S hs).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))
  · intro odd T size load nbr
    obtain ⟨M, B, Z, first, second, dis, loss, tests, small⟩ :=
      choose d dc G T reg mu gap size load nbr
    have regular := regular_layers G reg loss
    refine ⟨M, B, Z, first, second, dis, loss, tests, small, mu_doubleHost G mu,
      regular, copies_layers G loss, ?_⟩
    intro lab
    have even : Even (d - 1) := by
      obtain ⟨k, hk⟩ := odd
      exact ⟨k, by omega⟩
    exact split d da (doubleHost G) _ lab regular even (by omega) (by omega) cap
      (initial_layers G loss gap)

end
end MultiTotal.Factor

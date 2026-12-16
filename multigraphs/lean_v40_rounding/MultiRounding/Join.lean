import MultiRounding.Matrix
import MultiRounding.UsageTests

/-! A single choice of signs controls the missed sites, the named
edge counts, and all induced counts on the specified region. -/

namespace MultiTotal.Rounding

open Finset TotalColoring TotalColoring.Round TotalColoring.Split
open scoped Classical
noncomputable section

def JoinAt (d p μ : ℕ) :=
  ∀ {I V E : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (M N : I → Finset E) (k : ℕ) (X : Finset V)
    (T : Finset (Finset (I × V))) (W : Finset (Finset E)),
    0 < k → (∀ i, G.Matching (M i)) → (∀ i, G.Matching (N i)) →
    2 * Fintype.card I ≤ d →
    (∀ x ∈ X, ∀ y ∈ X, load (tower G M) (tower G N) x y ≤ μ*k) →
    (∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p) →
    (∀ S ∈ T, losses (tower G M) S + losses (tower G N) S ≤ 2002 * d) →
    (∀ x, (W.filter fun R => x ∈ scope G R).card ≤ d ^ p) →
    (∀ R ∈ W, ∀ i, (M i ∩ R).card ≤ 1) → (∀ R ∈ W, ∀ i, (N i ∩ R).card ≤ 1) →
    (∀ c : (chain (tower G M) (tower G N)).ConnectedComponent,
      (univ.filter fun z => mark (tower G M) (tower G N) z = c).card ≤ d ^ 9) →
    ∃ J : I → Finset E, (∀ i, J i ⊆ M i ∪ N i ∧ G.Matching (J i)) ∧
      (∀ S ∈ T, |losses (tower G J) S -
        (losses (tower G M) S + losses (tower G N) S)/2| ≤ err d) ∧
      (∀ R ∈ W, |usage J R - (usage M R + usage N R)/2| ≤ err d) ∧
      ∀ S ⊆ X, |2 * volume (tower G J) S - volume (tower G M) S - volume (tower G N) S| ≤
        (Real.sqrt (2*d) + Real.sqrt (S.card * (k * err d))) * S.card

theorem joining (p μ : ℕ) (mp : 1 ≤ μ) :
    ∃ D : ℕ, ∀ d ≥ D, JoinAt d p μ := by
  let C := 2002 + 8 * (μ:ℝ)
  have hc : 2002 ≤ C := le_add_of_nonneg_right (by positivity)
  have twoC : 2 ≤ C := by linarith only [hc]
  obtain ⟨D, ready⟩ := Rounding.signs (p+9) μ C (le_add_of_nonneg_left (by norm_num)) mp
  refine ⟨max D 2, ?_⟩
  intro d hd I V E _ _ _ _ _ G M N k X T W pos hm hn count entry few cap readers am an size
  obtain ⟨large, two⟩ := max_le_iff.mp hd
  let A := tower G M
  let B := tower G N
  have ha := tower_thin G M hm
  have hb := tower_thin G N hn
  have data := matrix_delta (p := p) (μ := μ) A B k X two (tower_layered G M)
    (tower_layered G N) ha hb count entry size
  have few' (x) : (T.filter fun S => x ∈ S).card ≤ d ^ (p+2) :=
    (few x).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have read' (x) : (W.filter fun R => x ∈ scope G R).card ≤ d ^ (p+2) :=
    (readers x).trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨U, ok⟩ := loss_tests A B ha hb T few' size twoC
    (fun S hs => (cap S hs).trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))
  obtain ⟨U', works⟩ := usage_tests G M N W read' size twoC count am an
  have joint := ok.combine works two
  rw [show p+2+9+1 = p+9+3 by omega] at joint
  obtain ⟨f, good, edges⟩ := ready d large X (Nat.cast_pos.mpr pos) data joint
  refine ⟨joinNames G M N f, fun i => ⟨joinNames_sub G M N f i,
    joinNames_matching G M N f hm hn i⟩, ?_, ?_, ?_⟩
  · intro S hs
    rw [tower_joinNames]
    simpa only [Sum.elim_inl, mean_losses] using good (.inl S) (inl_mem_disjSum.mpr hs)
  · intro R hr
    rw [← mean_usage G M N R]
    exact good (.inr R) (inr_mem_disjSum.mpr hr)
  · intro S hs
    rw [tower_joinNames]
    simpa only [delta_volume] using edges S hs

end
end MultiTotal.Rounding

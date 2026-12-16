import MultiTotal.RegularCopy
import MultiTotal.Statements

/-! Apply Lemma 2.1 to the two large-degree assertions at the same thresholds. -/

namespace MultiTotal

def Regular13 (D : ℕ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
    (∀ v, G.deg v = G.delta) → G.mu ≤ 2 → D ≤ G.delta → G.chi ≤ G.delta + 2

def Regular16 (m D : ℕ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
    (∀ v, G.deg v = G.delta) → G.mu ≤ m → D ≤ max G.delta (G.index - 1) →
      G.chi ≤ max (G.delta + 2) (G.index + 1)

variable {V E : Type} [Fintype V] [Fintype E] {m D : ℕ}

theorem Regular13.bound (step : Regular13 D) (G : Graph V E)
    (hm : G.mu ≤ 2) (hd : D ≤ G.delta) : G.chi ≤ G.delta + 2 := by
  obtain ⟨W, F, hW, hF, H, hi, hreg, hdeg, hmu, _⟩ := G.regularize
  have hr (w : W) := (hreg w).trans hdeg.symm
  have bound := step H hr (hmu.trans (max_le (by decide) hm)) (hd.trans hdeg.ge)
  exact hi.chi_le.trans (by rwa [hdeg] at bound)

theorem Regular16.bound (step : Regular16 m D) (hm : 0 < m) (G : Graph V E)
    (hmu : G.mu ≤ m) (hd : D ≤ max G.delta (G.index - 1)) :
    G.chi ≤ max (G.delta + 2) (G.index + 1) := by
  obtain ⟨W, F, hW, hF, H, hi, hreg, hdeg, hmult, hk⟩ := G.regularize
  have hr (w : W) := (hreg w).trans hdeg.symm
  have bound := step H hr (hmult.trans (max_le hm hmu)) (by rwa [hdeg, hk])
  exact hi.chi_le.trans (by rwa [hdeg, hk] at bound)

theorem theorem13_of_regular (hD : 0 < D) (step : Regular13 D) : Theorem13 :=
  ⟨D, hD, fun G => step.bound G⟩

theorem theorem16_of_regular
    (step : ∀ m : ℕ, 0 < m → ∃ D : ℕ, 0 < D ∧ Regular16 m D) : Theorem16 := by
  intro m hm
  obtain ⟨D, hD, h⟩ := step m hm
  exact ⟨D, hD, fun G => h.bound hm G⟩

end MultiTotal

import TotalColoring.SelectionVacancyMean

/-!
# Vacancy first moments at a vertex and in a neighbourhood

Each physical end is counted in its own row. This keeps both incidences
when a selected path has its two ends in the same neighbourhood.
-/

namespace TotalColoring.Selection.Incidence

open Finset

noncomputable section

variable {P A V C : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
  (I : Incidence P V C)

theorem nearby_rows (x : V) (c : C) (p : P) :
    p ∈ I.nearby x c ↔ ∃ y ∈ I.closed x, p ∈ I.row y c := by
  constructor
  · intro h
    obtain ⟨hc, y, hy, hend⟩ := mem_filter.mp h
    exact ⟨y, hy, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hend⟩, hc⟩⟩
  · rintro ⟨y, hy, hp⟩
    obtain ⟨he, hc⟩ := mem_inter.mp hp
    exact mem_filter.mpr ⟨hc, y, hy, (mem_filter.mp he).2⟩

def colourCount (S : Schedule P A) (n : ℕ) (x : V) (c : C) :=
  S.endCount n (I.closed x) (fun y => I.row y c)

theorem colour_zero (S : Schedule P A) (n : ℕ) (x : V) (c : C) :
    (fun z => I.colourCount S n x c z = 0) = S.vacant n (I.nearby x c) :=
  S.endCount_zero n _ _ _ (I.nearby_rows x c)

theorem colour_ge (S : Schedule P A) (n : ℕ) (x : V) (c : C) (z : P → A) :
    (S.chosen n (I.nearby x c) z).card ≤ I.colourCount S n x c z :=
  S.endCount_ge n _ _ _ (fun p => (I.nearby_rows x c p).mp) z

variable [Fintype C]

theorem incident_rows (x : V) (p : P) : p ∈ I.incident x ↔ ∃ c ∈ univ, p ∈ I.row x c := by
  constructor
  · intro he
    exact ⟨I.colour p, mem_univ _, mem_inter.mpr ⟨he, by simp [family]⟩⟩
  · rintro ⟨c, _, hc⟩
    exact (mem_inter.mp hc).1

def vertexCount (S : Schedule P A) (n : ℕ) (x : V) := S.endCount n univ (I.row x)

theorem vertex_zero (S : Schedule P A) (n : ℕ) (x : V) :
    (fun z => I.vertexCount S n x z = 0) = S.vacant n (I.incident x) :=
  S.endCount_zero n _ _ _ (I.incident_rows x)

variable {R n : ℕ} (D : Policy P R) {B : BitTable P R}
  (hB : D.recipe.calibrated B) (hn : n ≤ R)
  (hσ : ∀ i, 0 ≤ D.sigma i) (hf : ∀ p, 0 ≤ D.weight p) (hΔ : 0 < D.degree)
  (hrow : ∀ x c, ∑ p ∈ I.row x c, D.weight p ≤ 1)

include hB hn hσ hf hΔ hrow in
theorem vertex_mean (x : V) :
    B.source.law.mean (I.vertexCount (D.tests.schedule R R) n x) ≤
      timeSum D.sigma n * Fintype.card C / D.degree := by
  have h := D.mean_bound hB hn hσ hf hΔ univ (I.row x) (fun c _ => hrow x c)
  rw [card_univ] at h
  exact h.trans (le_of_eq (by ring))

omit [Fintype C] in
include hB hn hσ hf hΔ hrow in
theorem colour_mean (x : V) (c : C) :
    B.source.law.mean (I.colourCount (D.tests.schedule R R) n x c) ≤
      (I.closed x).card * (timeSum D.sigma n / D.degree) :=
  D.mean_bound hB hn hσ hf hΔ (I.closed x) (fun y => I.row y c) (fun y _ => hrow y c)

include hB hn hσ hf hΔ hrow in
theorem vertex_lower {ε : ℝ} (ht : timeSum D.sigma n * Fintype.card C / D.degree ≤ 1 - ε / 8)
    (x : V) :
    ε / 8 ≤ 1 - timeSum D.sigma n * Fintype.card C / D.degree ∧
      1 - timeSum D.sigma n * Fintype.card C / D.degree ≤
        B.source.law.prob ((D.tests.schedule R R).vacant n (I.incident x)) := by
  have h := B.source.law.vertex_vacancy _ (I.vertex_mean D hB hn hσ hf hΔ hrow x) ht
  rw [vertex_zero] at h
  exact h

omit [Fintype C] in
include hB hn hσ hf hΔ hrow in
theorem colour_lower {β γ : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hγ : γ = β / 10000000000000)
    (ht : timeSum D.sigma n ≤ 1 + γ) (hlarge : 1 / D.degree ≤ β / 1000000000)
    (x : V) (c : C) (hclosed : ((I.closed x).card : ℝ) ≤ D.degree + 1)
    (alt : ((I.closed x).card : ℝ) ≤ (1 - β / 100) * D.degree + 1 ∨
      β / 160000000 ≤ B.source.law.prob
        (fun z => 2 ≤ I.colourCount (D.tests.schedule R R) n x c z)) :
    max (1 - timeSum D.sigma n) γ / 2 ≤
      B.source.law.prob ((D.tests.schedule R R).vacant n (I.nearby x c)) := by
  let N := I.colourCount (D.tests.schedule R R) n x c
  have ht₀ := (time_bounds hσ n).1
  have hmean (a : ℝ) (hc : ((I.closed x).card : ℝ) ≤ a * D.degree + 1) :
      B.source.law.mean N ≤ timeSum D.sigma n * (a + 1 / D.degree) := by
    refine le_trans (I.colour_mean D hB hn hσ hf hΔ hrow x c) ?_
    refine le_trans (mul_le_mul_of_nonneg_right hc (div_nonneg ht₀ hΔ.le)) (le_of_eq ?_)
    field_simp
  have hu := B.source.law.colour_vacancy N hβ hβ' hγ ht₀ ht hlarge
    (hmean 1 (by simpa using hclosed)) (alt.imp_left (hmean (1 - β / 100)))
  unfold N at hu
  rw [colour_zero] at hu
  exact hu

end

end TotalColoring.Selection.Incidence

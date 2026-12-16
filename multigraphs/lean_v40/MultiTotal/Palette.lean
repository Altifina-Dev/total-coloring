import MultiTotal.PaletteInput

namespace MultiTotal

open Finset Overfull Overfull.V64 Palette
open scoped Classical

namespace Graph

variable {V E : Type} [Fintype E] (G : Graph V E)

theorem toOverfull_support : (bundleSupport G.toOverfull) = G.support := by
  ext x y
  rw [bundleSupport, SimpleGraph.fromEdgeSet_adj]
  change ((copies G.toOverfull s(x, y)).Nonempty ∧ x ≠ y) ↔ (G.bundle x y).Nonempty
  rw [copies_mk, G.toOverfull_parallel]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  obtain ⟨e, he⟩ := h
  exact (mem_filter.mp he).2.1

theorem heavy_one : heavyBundleGraph G.toOverfull 1 = G.support := by
  rw [← G.toOverfull_support, heavyBundleGraph, bundleSupport]
  apply congrArg SimpleGraph.fromEdgeSet
  ext e
  change (1 : ℝ) ≤ (copies G.toOverfull e).card ↔ (copies G.toOverfull e).Nonempty
  rw [Nat.one_le_cast]
  exact card_pos

/-- A natural-number name for each color in the finite palette. -/
def RealizesPalette {q : ℕ} (P : V → Finset (Fin q)) : Prop :=
  ∃ c : E → ℕ, G.Proper univ c ∧ (∀ e, c e < q) ∧
    ∀ x, (G.star univ x).image c = (P x).image Fin.val

theorem of_palette_realization {q : ℕ} {P : V → Finset (Fin q)}
    (h : PaletteRealization G.toOverfull P) : G.RealizesPalette P := by
  obtain ⟨f, proper, colors⟩ := h
  refine ⟨fun e => (f e).val, G.toOverfull_proper.mp proper, fun e => (f e).isLt, ?_⟩
  intro x
  ext a
  constructor
  · intro ha
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨f e, (colors x _).mpr
      ⟨e, G.toOverfull_incident.mpr (G.mem_star.mp he).2, rfl⟩, rfl⟩
  · intro ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨e, he, rfl⟩ := (colors x _).mp hi
    exact mem_image.mpr ⟨e, G.mem_star.mpr ⟨mem_univ _, G.toOverfull_incident.mp he⟩, rfl⟩

end Graph

/-- Theorem 2.4. The ordinary shape requires all ordered pairs, including
equal endpoints. The bipartite shape takes the first vertex in A and the
second in B. Column conditions include parity or balance and the bound on
omissions in each part. -/
def Theorem24 : Prop :=
  ∀ t : ℕ, 0 < t → ∀ b : ℝ, 0 < b → ∀ L : ℕ, Odd L → 3 ≤ L →
    ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, 0 < m₀ ∧
      ∀ q : ℕ, 0 < q → ∀ {V E : Type} [Fintype V] [Fintype E]
        (G : Graph V E) (P : V → Finset (Fin q)) (S : CoreShape V),
        G.mu ≤ t → S.fits G.support → properShores S → m₀ ≤ S.size →
        (∀ x, (P x).card = G.deg x) → balancedColumns P S → columnMissing S P η →
        (∀ u v, S.admissible u v →
          b * (S.size : ℝ) ^ (L - 1) ≤ G.namedWalkCount L u v) →
        (∀ x, ((q - (P x).card : ℕ) : ℝ) ≤ η * S.size) →
        G.RealizesPalette P

theorem theorem_2_4_of_overfull (upstream : MultigraphPrescribedPaletteTheorem) : Theorem24 := by
  intro t ht b hb L odd len
  have tp : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have one : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
  let a := min 1 (b / (t : ℝ) ^ L)
  have ap : 0 < a := lt_min zero_lt_one (div_pos hb (pow_pos tp L))
  obtain ⟨η, hp, m₀, pos, applyPalette⟩ := upstream
    a (1 / (t : ℝ)) ap (min_le_left _ _) (div_pos zero_lt_one tp)
    (div_le_one_of_le₀ one tp.le) L odd len
  refine ⟨η, hp, m₀, pos, ?_⟩
  intro q hq V E _ _ G P S hm fits _ large rows bal miss walks missing
  have support : S.fits (bundleSupport G.toOverfull) := by
    rw [G.toOverfull_support]
    exact fits
  have density : walkDensity (heavyBundleGraph G.toOverfull ((1 / (t : ℝ)) * t)) S a L := by
    rw [one_div_mul_cancel tp.ne', G.heavy_one]
    exact fun x y h => G.support_walk_bound ht hm (walks x y h)
  have size (x : V) : (P x).card = G.toOverfull.degree x :=
    (rows x).trans (G.toOverfull_degree x).symm
  have absent (x : V) : ((q - (P x).card : ℕ) : ℝ) ≤ η * t * S.size :=
    (missing x).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hp.le one) (Nat.cast_nonneg _))
  exact G.of_palette_realization
    (applyPalette t q ht hq V E G.toOverfull P S (G.toOverfull_cap hm)
      support large density size absent bal miss)

end MultiTotal

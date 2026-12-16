import MultiTotal.AssemblyRows
import MultiTotal.LargeDegree
import Overfull.V64PaletteTheorem

/-! Theorem 2.4 and the last step of Sections 5 and 14. The existence
of the exterior coloring and compatible core data is a separate task. -/

namespace MultiTotal

theorem theorem_2_4 : Theorem24 :=
  theorem_2_4_of_overfull Overfull.V64.multigraph_prescribed_palette_theorem

namespace CoreAssembly

variable {V E : Type} {G : Graph V E} {q : ℕ} (A : CoreAssembly G q)

/-- Realize the palettes on every retained graph without changing any
exterior edge or any vertex color. -/
theorem finish [Fintype E] (hq : 0 < q) (ready : A.Ready theorem_2_4) :
    ∃ d : E → ℕ, A.Completion d :=
  A.complete theorem_2_4 hq ready

theorem bound [Fintype V] [Fintype E] {G : Graph V E}
    (B : CoreAssembly G (G.delta + 2)) (ready : B.Ready theorem_2_4) :
    G.chi ≤ G.delta + 2 :=
  B.chi_le theorem_2_4 (by omega) ready

end CoreAssembly

/-- Sufficient construction in the regular case of 1.3. -/
theorem theorem13_of_cores {D : ℕ} (pos : 0 < D)
    (cores : ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      (∀ v, G.deg v = G.delta) → G.mu ≤ 2 → D ≤ G.delta →
        ∃ A : CoreAssembly G (G.delta + 2), A.Ready theorem_2_4) : Theorem13 := by
  apply theorem13_of_regular pos
  intro V E _ _ G reg mu large
  obtain ⟨A, ready⟩ := cores G reg mu large
  exact A.bound ready

/-- The same last step for 1.6, after the disjoint star and regular
extension. Only the parallel case subject to the odd cut bounds is needed. -/
theorem theorem16_of_cores
    (cores : ∀ m : ℕ, 2 ≤ m → ∃ D : ℕ,
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
        (∀ v, G.deg v = G.delta) → 2 ≤ G.mu → G.mu ≤ m → D ≤ G.delta → G.OddCuts →
          ∃ A : CoreAssembly G (G.delta + 2), A.Ready theorem_2_4) : Theorem16 := by
  apply theorem16_of_parallel
  intro m hm
  obtain ⟨D, step⟩ := cores m hm
  refine ⟨D, ?_⟩
  intro V E _ _ G reg mulow mu large cuts
  obtain ⟨A, ready⟩ := step G reg mulow mu large cuts
  exact A.bound ready

end MultiTotal

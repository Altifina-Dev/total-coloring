import MultiTotal.Simple
import MultiTotal.AllDegrees

/-! What remains after the regular reduction, the v66 simple case and
the odd cut test. The two implications at the end have explicit premises. -/

namespace MultiTotal

open Finset
open scoped Classical

/-- The parameter-one instance includes the precise threshold in 1.6. -/
theorem theorem_1_6_simple :
    ∃ D : ℕ, 0 < D ∧ ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      G.mu ≤ 1 → D ≤ max G.delta (G.index - 1) →
        G.chi ≤ max (G.delta + 2) (G.index + 1) := by
  obtain ⟨D, pos, ok⟩ := Graph.simple_large
  refine ⟨D, pos, ?_⟩
  intro V E _ _ G hm hd
  have := G.vizing
  exact (ok G hm (by omega)).trans (le_max_left _ _)

/-- Section 1, the implication for multiplicities at most two. -/
theorem fixed_two_of_13 (h : Theorem13) :
    ∃ D : ℕ, 0 < D ∧ ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E),
      G.mu ≤ 2 → D ≤ max G.delta (G.index - 1) →
        G.chi ≤ max (G.delta + 2) (G.index + 1) := by
  obtain ⟨D, pos, ok⟩ := h
  refine ⟨D + 1, by omega, ?_⟩
  intro V E _ _ G hm hd
  have := G.vizing
  exact (ok G hm (by omega)).trans (le_max_left _ _)

namespace Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- The extra high-index case that 1.3 must cover even when 1.6 is known. -/
theorem double_obstruction (reg : ∀ v, G.deg v = G.delta)
    (mu : G.mu = 2) (hi : G.delta + 1 < G.index) :
    G.index = G.delta + 2 ∧ ∃ X : Finset V, Odd X.card ∧ 3 ≤ X.card ∧
      G.delta + 1 < 2 * X.card ∧ X.card + (G.boundary X).card ≤ G.delta ∧
      (G.delta + 1) * (X.card - 1) < 2 * (G.inside X).card := by
  have := G.vizing
  refine ⟨by omega, ?_⟩
  have ns : ¬ G.Sparse (G.delta + 1) := fun h => hi.not_ge (theorem_2_2 G _ le_rfl h)
  unfold Sparse at ns
  push Not at ns
  obtain ⟨X, odd, size, many⟩ := ns
  have lo : G.delta + 1 < 2 * X.card := by
    by_contra! h
    exact many.not_ge ((G.inside_le_mu X mu.le).trans (Nat.mul_le_mul_right _ h))
  have eq : X.card * G.delta = 2 * (G.inside X).card + (G.boundary X).card := by
    simpa [reg] using G.sum_inside X
  have h : (G.delta + 1) * (X.card - 1) + (G.delta + 1) = X.card * G.delta + X.card := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), add_mul,
      one_mul, mul_comm]
  exact ⟨X, odd, size, lo, by omega, many⟩

end Graph

def ParallelCuts (m D : ℕ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E), (∀ v, G.deg v = G.delta) →
    2 ≤ G.mu → G.mu ≤ m → D ≤ G.delta → G.OddCuts → G.chi ≤ G.delta + 2

def DoubleDense (D : ℕ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E), (∀ v, G.deg v = G.delta) →
    G.mu = 2 → D ≤ G.delta → G.index = G.delta + 2 →
    ∀ X : Finset V, Odd X.card → 3 ≤ X.card → G.delta + 1 < 2 * X.card →
      X.card + (G.boundary X).card ≤ G.delta →
      (G.delta + 1) * (X.card - 1) < 2 * (G.inside X).card → G.chi ≤ G.delta + 2

theorem theorem16_of_parallel
    (step : ∀ m : ℕ, 2 ≤ m → ∃ D, ParallelCuts m D) : Theorem16 := by
  obtain ⟨d, pos, ok⟩ := Graph.simple_large
  apply theorem16_of_cuts
  intro m _
  obtain ⟨D, cut⟩ := step (max m 2) (le_max_right _ _)
  refine ⟨max D d, by omega, ?_⟩
  intro V E _ _ G reg hm hd ho
  by_cases small : G.mu ≤ 1
  · exact ok G small (by omega)
  exact cut G reg (by omega) (by omega) (by omega) ho

theorem theorem13_of_parallel {D R : ℕ}
    (cut : ParallelCuts 2 D) (dense : DoubleDense R) : Theorem13 := by
  obtain ⟨d, pos, ok⟩ := Graph.simple_large
  apply theorem13_of_regular (D := max d (max D R)) (by omega)
  intro V E _ _ G reg hm hd
  by_cases small : G.mu ≤ 1
  · exact ok G small (by omega)
  by_cases hi : G.index ≤ G.delta + 1
  · exact cut G reg (by omega) hm (by omega) (G.odd_cuts_of_index reg hi)
  obtain ⟨eq, X, odd, size, lo, bd, many⟩ := G.double_obstruction reg (by omega) (by omega)
  exact dense G reg (by omega) (by omega) eq X odd size lo bd many

end MultiTotal

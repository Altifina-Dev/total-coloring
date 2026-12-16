import MultiTotal.Fixed
import MultiTotal.OddCliqueBounds

/-! Section 14 uses the index assumption only through lower bounds on odd
cuts. At the degree of the regular extension, those bounds are equivalent
to the index assumption by Theorem 2.2. -/

namespace MultiTotal

open Finset
open scoped Classical

namespace Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

def OddCuts : Prop :=
  ∀ X : Finset V, Odd X.card → G.delta + 1 ≤ X.card + (G.boundary X).card

theorem sparse_iff_oddCuts (reg : ∀ v, G.deg v = G.delta) :
    G.Sparse (G.delta + 1) ↔ G.OddCuts := by
  have count (X : Finset V) (pos : 1 ≤ X.card) :
      2 * (G.inside X).card ≤ (G.delta + 1) * (X.card - 1) ↔
      G.delta + 1 ≤ X.card + (G.boundary X).card := by
    have eq : X.card * G.delta = 2 * (G.inside X).card + (G.boundary X).card := by
      simpa [reg] using G.sum_inside X
    have h : (G.delta + 1) * (X.card - 1) + (G.delta + 1) = X.card * G.delta + X.card := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel pos, add_mul, one_mul, mul_comm]
    omega
  constructor
  · intro sparse X ho
    by_cases h : 3 ≤ X.card
    · exact (count X (by omega)).mp (sparse X ho h)
    obtain ⟨i, hi⟩ := ho
    obtain ⟨x, hx⟩ := card_eq_one.mp (show X.card = 1 by omega)
    have empty : G.inside X = ∅ := by
      refine eq_empty_of_forall_notMem fun e he => ?_
      obtain ⟨_, a, b⟩ := mem_filter.mp he
      rw [hx, mem_singleton] at a b
      exact G.ne e (a.trans b.symm)
    exact (count X (by omega)).mp (by simp [empty])
  · exact fun cut X ho h => (count X (by omega)).mpr (cut X ho)

theorem odd_cuts_of_index (reg : ∀ v, G.deg v = G.delta) (hi : G.index ≤ G.delta + 1) :
    G.OddCuts :=
  (G.sparse_iff_oddCuts reg).mp (G.sparse_of_edges (G.edges_index.mono hi))

theorem index_of_odd_cuts (gs : GoldbergSeymour) (reg : ∀ v, G.deg v = G.delta)
    (ho : G.OddCuts) : G.index ≤ G.delta + 1 :=
  gs G _ le_rfl ((G.sparse_iff_oddCuts reg).mpr ho)

end Graph

def CutCase (m D : ℕ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E), (∀ v, G.deg v = G.delta) →
    G.mu ≤ m → D ≤ G.delta → G.OddCuts → G.chi ≤ G.delta + 2

theorem theorem16_of_cuts
    (step : ∀ m : ℕ, 0 < m → ∃ D : ℕ, 0 < D ∧ CutCase m D) : Theorem16 := by
  apply theorem16_of_fixed
  intro m hm
  obtain ⟨D, pos, ok⟩ := step m hm
  refine ⟨D, pos, ?_⟩
  intro V E _ _ G reg mu large low
  exact ok G reg mu large (G.odd_cuts_of_index reg low)

end MultiTotal

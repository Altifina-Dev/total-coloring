import TotalColoring.FlowLoadsPick

/-! Combine the two types of choices on an arbitrary table. Keeping
the sums on the abstract vertex type fixes the same decidable
membership tests as in the conflict estimates. -/

namespace TotalColoring.Flow

open StoppedWalk Finset
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] {n : ℕ} {S : C → Finset V}
    {σ t δ b p f a : ℝ} {M R K : Matrix V V ℝ} {X : Finset V} {good : V → Prop}

namespace Table

variable (T : Table S n)

abbrev visitLoad (c : C) (v : V) : ℝ :=
  ∑ x ∈ S c, ∑ w : Pick V n, if v ∈ Pick.tail w then weight T.direct T.long c x w else 0

theorem visit_le (c : C) (v : V) (h : JumpData X M R K good σ t δ b p)
    (miss : ∀ x ∈ S c, ¬good x)
    (dom : ∀ x y r, T.long c x y r ≤ 2 * pairWeight (R + K) M n x y r)
    (direct : ∑ x, T.direct c x v ≤ f) :
    T.visitLoad c v ≤ f + 4 * (n : ℝ) * (b * p) := by
  unfold visitLoad
  simp_rw [T.visit_row]
  rw [sum_add_distrib]
  exact add_le_add ((sum_le_sum_of_subset_of_nonneg (subset_univ (S c))
    (fun x _ _ => T.first c x v)).trans direct) (h.pair_visit _ miss _ dom v)

variable [Fintype C]

abbrev insertLoad (u v : V) : ℝ :=
  ∑ c, ∑ x ∈ S c, ∑ w : Pick V n, if ∃ edge ∈ Pick.jumps x w, sameEdge u v edge.1 edge.2
    then weight T.direct T.long c x w else 0

end Table

variable [Fintype C]

abbrev startCount (S : C → Finset V) (x : V) := (univ.filter fun c => x ∈ S c).card

theorem Table.insert_le (T : Table S n) {F : C → Matrix V V ℝ} {ok : C → V → Prop}
    (u v : V) (h : ∀ c, JumpData X (F c) R K (ok c) σ t δ b p)
    (cap : ∀ x y, (R + K) x y ≤ p) (pn : 0 ≤ p) (miss : ∀ c, ∀ x ∈ S c, ¬ok c x)
    (dom : ∀ c x y r, T.long c x y r ≤ 2 * pairWeight (R + K) (F c) n x y r)
    (few : ∀ x, (startCount S x : ℝ) ≤ a)
    (direct : ∑ c, (T.direct c u v + T.direct c v u) ≤ f) :
    T.insertLoad u v ≤ f + (4 * p * a + (Fintype.card C : ℝ) * (4 * n * (b * p) * p)) := by
  unfold Table.insertLoad
  simp_rw [T.insert_row, sum_add_distrib]
  exact add_le_add ((sum_le_sum fun c _ => T.direct_charge c u v).trans direct)
    (pair_insert_total (R := fun _ => R) (K := fun _ => K) h (fun _ => cap)
      pn S miss T.long dom few u v)

end
end TotalColoring.Flow

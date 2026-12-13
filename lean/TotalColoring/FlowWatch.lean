import TotalColoring.FlowWatchIncidence
import TotalColoring.FlowWatchMass
import TotalColoring.FlowTests

/-! Section 7, visited vertices. Charge both kinds of tests against
the same budget for a fixed choice at one start. -/

namespace TotalColoring.Flow.Table

open Finset
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] {S : C → Finset V}
    {n k b : ℕ} (T : Table S n) {p : ℝ}

theorem watch_counts (U : Finset (Finset V)) (hn : 0 < n) (hk : 0 < k)
    (visits : ∀ c v, T.visitLoad c v ≤ p)
    (few : ∀ v, (U.filter fun Y => v ∈ Y).card ≤ b)
    (sets : ∀ c, ∀ Y ∈ U, 12 * (((S c ∩ Y).card : ℝ) + Y.card * p) ≤ k)
    (points : ∀ v, 12 * ((startCount S v : ℝ) + Fintype.card C * p) ≤ k)
    (small : ((2*n+1 : ℝ) * (b+1)) * (1/2 : ℝ)^k ≤ 1/128) :
    Counts T.law (1/128) (fun x => WatchBound S x U k) := by
  refine ⟨Test C V, inferInstance, visitTest U, fun _ => k, fun t => T.hitMass (visitTest U t),
    fun _ => le_rfl, fun _ => hk, ?_, ?_, ?_⟩
  · rintro (⟨c,Y⟩|v)
    · by_cases hy : Y ∈ U
      · exact le_trans (mul_le_mul_of_nonneg_left (T.set_mass visits U c Y hy) (by norm_num))
          (sets c Y hy)
      simp [hitMass, FlowChoice.chance, visitTest, hy]
    exact le_trans (mul_le_mul_of_nonneg_left (T.point_mass visits U v) (by norm_num)) (points v)
  · exact fun i a _ => (visit_incidence U hn few i a).trans small
  · exact fun x _ => WatchBound.of_tests hn U x

end TotalColoring.Flow.Table

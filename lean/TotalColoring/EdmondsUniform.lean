import TotalColoring.Edmonds
import TotalColoring.EdmondsDouble
import TotalColoring.EdmondsRestrict
import TotalColoring.EdmondsBoundary
import TotalColoring.SplitOrientation

/-! Section 3, uniform edge and miss probabilities. Each edge of a
simple graph is represented by its unique oriented name. -/

namespace TotalColoring

open Finset
open scoped Classical
noncomputable section

namespace Edmonds

theorem uniform {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {l r : E → V} {k N : ℕ} (kp : 0 < k) (np : 0 < N) (ne : ∀ e, l e ≠ r e)
    (deg : ∀ x, (cross l r {x}).card = k)
    (cut : ∀ S : Finset V, S.Nonempty → S.card ≤ N → k ≤ (cross l r S).card) :
    Uniform l r ((1 - (1 : ℝ) / N) / k) (1 / (N : ℝ)) :=
  restrict (doubled kp np ne deg cut).decompose

end Edmonds

namespace Split

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k N : ℕ} {b : ℝ}

theorem even_uniform (reg : G.IsRegularOfDegree k) (even : Even k) (np : 0 < N) (kb : 1 ≤ b * k)
    (gap : ∀ S : Finset V, S.card ≤ N → 2 * edges G S ≤ (1 - b) * k * S.card) :
    ∃ A : Finset (V × V), Orients G A ∧
      Edmonds.Uniform (fun e : ↥A => e.val.1) (fun e : ↥A => e.val.2)
        ((1 - (1 : ℝ) / N) / k) (1 / (N : ℝ)) := by
  obtain ⟨A, h⟩ := orient G (fun x => by rw [reg x]; exact even)
  have kp : 0 < k := Nat.pos_of_ne_zero (fun eq => by rw [eq] at kb; norm_num at kb)
  refine ⟨A, h, Edmonds.uniform kp np ?_ (fun x => (h.cut_unit x).trans (reg x))
    (h.cut_bound reg kb gap)⟩
  intro e
  exact ((h.edges _ _).mpr (Or.inl e.property)).ne

end Split
end
end TotalColoring

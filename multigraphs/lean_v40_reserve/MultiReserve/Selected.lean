import MultiReserve.Size
import MultiMain.GeometryExtraction

/-! The parts in the balanced host are the enlarged parts of the
same extraction. Their size, boundary and degree estimates can
therefore be used together for every paired side. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableRel G.underlying.Adj] {D n N J : ℕ} {α : ℕ → ℝ} {β γ r a lam₀ : ℝ}
    (X : G.Extraction D n N J α r a β γ) (c : Cutoffs N n)
    (concl : X.Conclusions c lam₀) (reg : ∀ x, G.deg x = D) (mu : G.mu ≤ 2)
    (large : 4 ≤ D) (width : 100 * r ≤ c.ρ) (small : a ≤ 1 / 10000)

local notation "P" => X.later.hostParts (X.later.tests c) X.bound X.positive X.first

include concl reg mu large width small

theorem selected_bounds :
    G.PadBounds (P) N D ∧ G.Geometry (P) N D c.θ (3 * rate N n) ∧
      ∀ i, (P).opposite i ≠ i → ((P).part i).Nonempty := by
  refine ⟨?_, X.geometry c concl reg mu large le_rfl, X.paired_nonempty (X.later.tests c)⟩
  exact X.later.host_bounds (X.later.tests c) X.bound X.positive X.first
    (by linarith only [width, c.width]) small (small_rate c) (initial_small c)
    (fun z _ => (X.later.threshold c (X.later.few c) z).2)

theorem selected_div :
    G.PadBounds (P) N D ∧ G.Geometry (P) N D c.θ (3 * (N : ℝ) / n) ∧
      ∀ i, (P).opposite i ≠ i → ((P).part i).Nonempty := by
  have eq : 3 * (N : ℝ) / n = 3 * rate N n := by
    rw [rate, div_eq_mul_inv, one_div, mul_assoc]
  rw [eq]
  exact X.selected_bounds c concl reg mu large width small

end MultiTotal.Graph.Extraction

import MultiDivision.Spoke
import MultiAttach.Model

/-! Side data retained when replacing a bipartite core. The local
graph consists of the center and its two sets of representatives.
The old incidences are recorded separately by their loads. -/

namespace MultiTotal.Side

open Finset
open scoped Classical
noncomputable section

structure Paired {C E : Type} (H : Graph C E) [Fintype C] [Fintype E]
    (p cut : ℕ) (w : C → ℕ) (θ : ℝ) (s : ℤ) (A B : Finset C) (z : C) : Prop where
  model : Attach.Model H p cut w θ
  data : Graph.SpokeData H ∅ A B z
  all : insert z (A ∪ B) = univ
  zero : w z = 0
  diff : (A.card:ℤ) - B.card = s
  budget : ∃ b τ, Group.Slack p b θ (H.deg z) τ ∧
    ∑ x ∈ A ∪ B, (p - (w x + H.deg x)) = τ
  cap : ∀ x ∈ A ∪ B, (w x:ℝ) ≤ p/50

end
end MultiTotal.Side

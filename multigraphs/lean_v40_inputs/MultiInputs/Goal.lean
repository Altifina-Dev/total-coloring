import MultiInputs.Estimates
import MultiEntry.ReserveResult

/-! The reserve must work for every subsequent choice of the
test family. The graph and the number of colors stay fixed. -/

namespace MultiTotal.Inputs

open Finset Division Division.Frame Iteration
open scoped Classical
noncomputable section

variable {V E I J C K : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def Outcome (T : Frame P C) (L Z : I → Finset V) (Y R : K → Finset V)
    (U : Finset (Finset V)) (reg : Finset V) (t N j a : ℕ) (z η b : ℝ) : Prop :=
  ∃ k A, Entry.Reserved T A k N j z ∧ ∀ X : Finset (Finset V),
    (∀ S ∈ X, S ⊆ reg ∧ S.card ≤ T.D) →
    (∀ x, (X.filter fun S => x ∈ S).card ≤ T.D^a) →
    ∃ (M : Fin t → Finset E), ∃ D F,
      Estimates T L Z Y R X U A N (20*z) η b M D F

end
end MultiTotal.Inputs

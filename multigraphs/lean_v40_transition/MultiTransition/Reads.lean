import MultiEntry.Point

/-! A single family of local tests for the star counts which
the next stage needs to inherit. -/

namespace MultiTotal.Transition

open Finset Division Division.Frame TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E J : Type} {G : Graph V E} {p : ℕ} [DecidableEq E]

def Reads (A : Finset E) (W : Finset (Finset E)) (f : Finset E → ℕ) :=
  ∃ D ∈ W, ∀ B ⊆ A, f B = (D ∩ B).card

structure Stars (P : Plan G J p) (A : Finset E) (W : Finset (Finset E)) : Prop where
  classes : ∀ x, x ∈ P.X ∨ x ∈ P.W → ∀ i, Reads A W (fun S => P.cl S x i)
  bags : ∀ x ∈ P.W, Reads A W (fun S => (P.bag S x).card)
  degree : ∀ x, Reads A W (fun S => (G.star S x).card)
  reps : ∀ x, x ∈ P.X ∨ x ∈ P.W → Reads A W (fun S => P.count S (.reps x))
  group : ∀ x, x ∈ P.X ∨ x ∈ P.W → ∀ i, Reads A W (fun S => P.count S (.group x i))
  into : ∀ x, x ∈ P.X ∨ x ∈ P.W → ∀ i, Reads A W (fun S => P.count S (.into x i))

end
end MultiTotal.Transition

import TotalColoring.KempeGraph

/-! Count the vertices in a part touched by a given edge color.
Balanced classes have counts differing by at most two on every part. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V C : Type} {G : SimpleGraph V}

def count (A : Classes G C) (S : Finset V) (a : C) : ℕ := (S.filter (used A a)).card

def Balanced (A : Classes G C) (parts : Finset (Finset V)) : Prop :=
  ∀ S ∈ parts, ∀ a b, count A S a ≤ count A S b + 2

end
end TotalColoring.Kempe

import MultiSelected.Avoid
import MultiSelected.Ends
import TotalColoring.SwitchInsert

/-! A selected path uses the same fixed choice of physical name
on a reserve jump as the transfer construction. A shortcut without a
physical name changes the occupancy of two opposite sides. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.Oriented TotalColoring.Oriented.System
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {m : ℕ}

def packSites (K : Trial V C m → Prop) (c : C) : Finset V :=
  univ.filter (changed K c)

def packEdges (G : Graph V E) (R F : Finset E) (u : ℝ) (L : Matrix V V ℝ)
    (K : Trial V C m → Prop) (c : C) : Finset E :=
  univ.filter fun e => ∃ p, K p ∧ p.1 = c ∧ Jump p (G.a e) (G.b e) ∧
    pick G R F u L (G.a e) (G.b e) = some e

end
end MultiTotal.Walk

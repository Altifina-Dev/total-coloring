import MultiTotal.Basic
import Mathlib.Basic.Real.Basic

/-! A usage test counts selected edge names. For the component
choices it suffices to read the first endpoint of each name. -/

namespace MultiTotal.Rounding

open Finset
noncomputable section

variable {V E I : Type}

def usage [Fintype I] [DecidableEq E] (M : I → Finset E) (R : Finset E) : ℝ :=
  ∑ i, ((M i ∩ R).card:ℝ)

def scope [DecidableEq V] (G : Graph V E) (R : Finset E) := R.image G.a

end
end MultiTotal.Rounding

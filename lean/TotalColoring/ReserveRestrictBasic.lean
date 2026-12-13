import TotalColoring.RestoreRestrict

/-! Section 5. Restriction retains the adjacency test of the larger graph. -/

namespace TotalColoring.Reserve

open Restore

instance restrictDecidable {C V : Type} (i : C) (P : SimpleGraph (C × V))
    [DecidableRel P.Adj] : DecidableRel (restrict i P).Adj := fun x y =>
  inferInstanceAs (Decidable (P.Adj (i, x) (i, y)))

end TotalColoring.Reserve

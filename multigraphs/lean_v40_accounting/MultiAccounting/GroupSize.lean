import MultiGrouped.Extract
import MultiTotalNext.SelectedCores

/-! Every selected shore contains its original vertices. For an
ordinary core the opposite index names the same nonempty part. -/

namespace MultiTotal.Accounting

open Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {d n N m : ℕ} {α : ℕ → ℝ} {β γ r a : ℝ} (Y : G.Extraction d n N m α r a β γ)
    (L : Y.later.Tests)

local notation "hostP" => Y.later.hostParts L Y.bound Y.positive Y.first

theorem group_left_ne (i : Y.GroupCore) :
    ((hostP).part ((Y.grouping L).head i)).Nonempty :=
  (Y.later.nonempty L i.val).1

theorem group_ne (i : Y.GroupCore) :
    ((hostP).part ((hostP).opposite ((Y.grouping L).head i))).Nonempty :=
  (Y.later.nonempty L i.val).2

end MultiTotal.Accounting

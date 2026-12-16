import MultiGrouped.PlanSites
import MultiFactors.Names

/-! A cell also contains its high vertices, but the representative
sets in any layer are exactly the original indexed sites. -/

namespace MultiTotal.Division.Sites.Planned

open Finset
open scoped Classical

variable {V E J C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {p D μ : ℕ} {S : Sites V J} {G : Graph V E} {lab : V → E → Fin p → Bool}
    {P : Plan G J p} (h : S.Planned G lab D μ P)
    (T : Frame P C) (F : Finset E) (k : ℕ)

include h

theorem B (i : J) :
    (T.layer F k).B i = univ.filter (fun x => S.ix x = some i) := by
  ext x
  simp only [Distribution.Layer.B, Frame.layer, h.part, mem_union, mem_filter, mem_univ,
    true_and]
  cases S.side x <;> simp

theorem reps (I : Finset J) :
    (T.layer F k).reps I = I.biUnion fun i => univ.filter (fun x => S.ix x = some i) := by
  unfold Distribution.Layer.reps
  exact congrArg I.biUnion (funext (h.B T F k))

end MultiTotal.Division.Sites.Planned

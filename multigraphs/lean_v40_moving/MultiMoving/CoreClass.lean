import MultiTransfer.Table
import MultiTotalNext.RoundPick
import MultiBalance.Weights
import TotalColoring.FlowLoadsTable

/-! Count exceptional starts by live vertex or by color, extending
the class count in MultiTransfer.Start to arbitrary named matchings.
Only the live vertices need to agree with the painting. -/

namespace MultiTotal.Shortcut

open Finset Walk TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype C]

theorem exceptional_sum (G : Graph V E) (U : C → Finset E) (S : Finset V)
    (e : V → Option I) (i : I) :
    (∑ c, ((exceptional G U S e c i).card : ℝ)) =
    ∑ x ∈ S.filter (fun x => e x = some i), (Round.missed G U x : ℝ) := by
  have eq (c : C) : exceptional G U S e c i =
      (S.filter (fun x => e x = some i)).filter (fun x => G.star (U c) x = ∅) := by
    ext x
    simp only [exceptional, mem_filter, not_nonempty_iff_eq_empty]
    tauto
  simp_rw [eq]
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  apply congrArg (Nat.cast : ℕ → ℝ)
  simp only [Round.missed, card_filter]
  rw [sum_comm]

variable {J : Type} {H : Graph V J} {r : ℕ}
    (G : Graph V E) (U : Fin r → Finset E) (S : Finset V) (e : V → Option I)
    (Y : H.Painting (Fin r))
    (hit : ∀ c, ∀ x ∈ S, (G.star (U c) x).Nonempty ↔ Y.hit c x)

include hit

theorem exceptional_free (i : I) :
    (∑ c, ((exceptional G U S e c i).card : ℝ)) =
    ∑ x ∈ S.filter (fun x => e x = some i), (Y.freeCount x : ℝ) := by
  rw [exceptional_sum]
  refine sum_congr rfl fun x hx => Nat.cast_inj.mpr ?_
  unfold Round.missed Graph.Painting.freeCount
  exact congrArg Finset.card (filter_congr fun c _ =>
    not_nonempty_iff_eq_empty.symm.trans (not_congr (hit c x (mem_filter.mp hx).1)))

theorem exceptional_set (c : Fin r) (i : I) :
    exceptional G U S e c i = S.filter (fun x => ¬ Y.hit c x ∧ e x = some i) :=
  filter_congr fun x hx => and_congr_left' (not_congr (hit c x hx))

theorem start_free [DecidableEq V] (x : V) (hx : x ∈ S) :
    startCount (misses G U S) x = Y.freeCount x := by
  unfold startCount Graph.Painting.freeCount
  refine congrArg Finset.card (filter_congr fun c _ => ?_)
  simp only [misses,mem_filter,hx,true_and,hit c x hx]

end
end MultiTotal.Shortcut

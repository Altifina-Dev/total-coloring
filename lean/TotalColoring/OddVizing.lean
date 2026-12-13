import TotalColoring.OddPalette
import TotalColoring.LateVizing
import Mathlib.Data.Nat.Log

/-! Section 5. Start with the largest power of two among the available
palette sizes. After the last halving, the sole class gives a matching
whose uncovered vertices are precisely the remaining missed set. -/

namespace TotalColoring.EvenHost

open Finset SimpleGraph Oriented.System
open scoped Classical

variable {V : Type} [Fintype V]

theorem start (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (reg : G.IsRegularOfDegree d) :
    ∃ n : ℕ, d < 2 ^ (n + 1) ∧ ∃ M : Classes G (Fin (2 ^ n)), single M := by
  obtain ⟨A, cover⟩ := vizing_classes (G := G) (p := d + 1) (fun x => by rw [reg x])
  let n := Nat.log 2 (d + 1)
  have lower : 2 ^ n ≤ d + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero d)
  let i := Fin.castLEEmb lower
  let M : Classes G (Fin (2 ^ n)) :=
    { edge := fun c => A.edge (i c)
      sub := fun h => A.sub h
      symm := fun h => A.symm h
      unique := fun h k => A.unique h k
      color := fun h k => i.injective (A.color h k) }
  refine ⟨n, lt_trans (Nat.lt_succ_self d) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _),
    M, ?_⟩
  intro x c e hc he
  have eq := A.free_card_of_cover cover x
  rw [reg x, Fintype.card_fin] at eq
  apply i.injective
  exact card_le_one.mp (Nat.add_left_cancel eq).le (i c) (mem_filter.mpr ⟨mem_univ _, hc⟩)
    (i e) (mem_filter.mpr ⟨mem_univ _, he⟩)

theorem end_matching {G : SimpleGraph V} (M : Classes G (Fin 1)) :
    ∃ (L : SimpleGraph V) (_ : DecidableRel L.Adj), L ≤ G ∧
      ∀ x, L.degree x = if x ∈ missed M then 0 else 1 := by
  let L : SimpleGraph V :=
    { Adj := M.edge 0
      symm := ⟨fun _ _ h => M.symm h⟩
      loopless := ⟨fun _ h => (M.sub h).ne rfl⟩ }
  refine ⟨L, inferInstance, fun _ _ h => M.sub h, ?_⟩
  intro x
  rw [← card_neighborFinset_eq_degree]
  split
  next hx =>
    obtain ⟨c, hc⟩ := (mem_missed M x).mp hx
    rw [Subsingleton.elim c 0] at hc
    exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun y hy =>
      hc y ((L.mem_neighborFinset x y).mp hy))
  next hx =>
    have used : ¬M.free 0 x := fun h => hx ((mem_missed M x).mpr ⟨0, h⟩)
    obtain ⟨y, edge⟩ := (Kempe.used_iff_not_free M 0 x).mpr used
    have unique : L.neighborFinset x = {y} := by
      ext z
      rw [mem_neighborFinset, mem_singleton]
      exact ⟨fun h => M.unique h edge, fun h => h.symm ▸ edge⟩
    rw [unique, card_singleton]

end TotalColoring.EvenHost

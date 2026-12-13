import TotalColoring.SlotsMixedBipartite
import TotalColoring.KempeTotals

/-! Boundary counts on a piece agree with the physical colour counts
on its image. Relabelling the palette preserves each signed discrepancy
and the sum of their absolute values. -/

namespace TotalColoring.Oriented.System.Classes

open Finset
open scoped Classical

variable {V C : Type} {G K : SimpleGraph V} {d : ℕ} (M : Classes K C)
    (r : C ≃ Fin (d + 2)) (sub : K ≤ G) (B : Paint G d)
    (edge : ∀ (e : G.edgeSet) x y, e.val = s(x, y) → ∀ c, B.edge e = some (r c) ↔ M.edge c x y)
    (P : Piece G)

include sub edge

theorem physical_hits (x : Fin P.n) (c : C) :
    P.hits B x (r c) ↔ ¬ M.free c (P.inclusion x) := by
  constructor
  · rintro ⟨e, hx, hc⟩ free
    obtain ⟨y, eq⟩ := Sym2.mem_iff_exists.mp hx
    exact free y ((edge e _ _ eq c).mp hc)
  · intro h
    by_contra no
    apply h
    intro y hit
    let e : G.edgeSet := ⟨s(P.inclusion x, y), sub (M.sub hit)⟩
    exact no ⟨e, Sym2.mem_mk_left _ _, (edge e _ _ rfl c).mpr hit⟩

theorem physical_count (S : Finset (Fin P.n)) (c : C) :
    (P.boundaryCount B S (r c) : ℝ) = M.count c (S.map P.inclusion.toEmbedding) := by
  rw [Piece.boundaryCount, count, filter_map, card_map]
  apply congrArg (fun U : Finset (Fin P.n) => (U.card : ℝ))
  exact filter_congr fun x _ => M.physical_hits r sub B edge P x c

theorem physical_discrepancy (S T : Finset (Fin P.n)) (c : C) :
    (P.discrepancy B S T (r c) : ℝ) =
      M.discrepancy (S.map P.inclusion.toEmbedding) (T.map P.inclusion.toEmbedding) c := by
  simp only [Piece.discrepancy, Int.cast_sub, Int.cast_natCast, M.physical_count r sub B edge,
    discrepancy, card_map]

theorem physical_total [Fintype C] (S T : Finset (Fin P.n)) :
    ((∑ i, (P.discrepancy B S T i).natAbs : ℕ) : ℝ) =
      ∑ c, |M.discrepancy (S.map P.inclusion.toEmbedding) (T.map P.inclusion.toEmbedding) c| := by
  rw [← r.sum_comp (fun i => (P.discrepancy B S T i).natAbs), Nat.cast_sum]
  apply sum_congr rfl
  intro c _
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, M.physical_discrepancy r sub B edge]

end TotalColoring.Oriented.System.Classes

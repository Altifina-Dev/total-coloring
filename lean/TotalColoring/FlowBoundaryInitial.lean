import TotalColoring.BalanceEarly
import TotalColoring.PhysicalHost
import TotalColoring.PhysicalPull
import TotalColoring.KempeRestrict

/-! Counting only original incidences removes auxiliary edges. A
recoloring of the covered graph preserves their sum over colors,
including on blocks with virtual edges. -/

namespace TotalColoring.Host.Parts

open Finset Oriented.System
open scoped Classical

variable {V I : Type} [Fintype V] (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : ℝ} {d r : ℕ} {R : P.Rows G L d}

theorem physical_volume [Fintype I] (L : ℝ) (d : ℕ) (i : I) :
    volume (P.physical G L d) (P.originalPart G L d i) = P.load G i := by
  have inside (x : V) (y) (adj : (P.physical G L d).Adj (.inl x) y) :
      ∃ z : V, (Sum.inl z : P.Vertex G L d) = y := by
    obtain ⟨_, z, _, _, eq⟩ := (SimpleGraph.map_adj (.inl : V ↪ P.Vertex G L d) _ _ _).mp adj
    exact ⟨z, eq⟩
  rw [originalPart, pull_volume (P.physical G L d) _ (P.keep G)
    (fun _ _ => SimpleGraph.map_adj_apply) inside, load, volume, Nat.cast_sum]

theorem physical_count_eq {F : SimpleGraph (P.Vertex G L d)}
    (B : Oriented.System.Classes F (Fin r)) (sub : F ≤ P.host G R) (i : I) (c : Fin r) :
    (B.restrict (P.physical G L d)).count c (P.originalPart G L d i) =
      P.boundaryCount G (B.colorGraph c) i := by
  rw [P.count_of_original G (B.restrict (P.physical G L d)) c i]
  · unfold boundaryCount
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split_ifs with h k k
    · rfl
    · exact (k h.1).elim
    · exact (h ⟨k, SimpleGraph.map_adj_apply.mpr
        ((P.original_adj G R x y).mp (sub (B.sub k)))⟩).elim
    · rfl
  intro x _ y edge
  obtain ⟨_, z, _, _, eq⟩ :=
    (SimpleGraph.map_adj (.inl : V ↪ P.Vertex G L d) _ _ _).mp edge.2
  exact ⟨z, eq.symm⟩

variable [Fintype I] {P G} {γ s : ℝ} {Q : SimpleGraph (P.Vertex G L d)}
    [DecidableRel Q.Adj] {T : Finset (Finset (P.Vertex G L d))}
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (a : P.Classes G R Q T J γ s)
    (B : Oriented.System.Classes (P.unionGraph G J) (Fin r)) (full : B.covers)

include a full

theorem Classes.boundary_sum (i : I) :
    (∑ c, P.boundaryCount G (B.colorGraph c) i) = ∑ c, P.boundaryCount G (J c) i := by
  unfold boundaryCount
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases edge : (P.unionGraph G J).Adj (.inl x) (.inl y)
  · obtain ⟨c, hc⟩ := full _ _ edge
    obtain ⟨k, hk⟩ := edge
    rw [sum_eq_single_of_mem c (mem_univ _)]
    · rw [sum_eq_single_of_mem k (mem_univ _)]
      · exact (ite_eq_left hc).trans (ite_eq_left hk.1).symm
      exact fun j _ ne => ite_eq_right fun e => SimpleGraph.disjoint_left.mp (a.sep ne) _ _ e hk.1
    exact fun j _ ne => ite_eq_right fun e => ne (B.color e hc)
  trans (0 : ℝ)
  · exact sum_eq_zero fun c _ => ite_eq_right fun e => edge (B.sub e)
  symm
  exact sum_eq_zero fun c _ => ite_eq_right fun e =>
    edge ⟨c, (P.strip_original G _ x y).mpr e⟩

end TotalColoring.Host.Parts

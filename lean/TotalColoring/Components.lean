import TotalColoring.Reduction
import TotalColoring.Connected

namespace TotalColoring

open SimpleGraph

/-- All unbounded orders are still allowed. Connectedness is the only
additional structural assumption after regularization. -/
def ConnectedRegularBound : Prop :=
  ∃ D : ℕ, ∀ (d : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    D ≤ d → 2 * d + 1 < Fintype.card V → G.Connected → G.IsRegularOfDegree d →
      Nonempty (Conformability.TotalColoring G (d + 2))

/-- The earlier dense result applied to any connected regular component. -/
theorem dense_components :
    ∃ D : ℕ, ∀ (d : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      D ≤ d → Fintype.card V ≤ 2 * d + 1 → G.Connected → G.IsRegularOfDegree d →
        Nonempty (Conformability.TotalColoring G (d + 2)) := by
  classical
  obtain ⟨D, dense⟩ := dense_orders
  refine ⟨D, ?_⟩
  intro d V _ G _ hd card conn reg
  let _ := conn.nonempty
  let e := Fintype.equivFin V
  let K := G.comap e.symm
  let iso : G ≃g K := ⟨e, by simp [K]⟩
  have eq := iso.maxDegree_eq.symm.trans (IsRegularOfDegree.maxDegree_eq G reg)
  have result := dense _ K (hd.trans_eq eq.symm) (by rwa [eq])
  rw [eq] at result
  obtain ⟨C⟩ := result
  exact C.of_occurs ⟨e.toEmbedding, fun {_ _} a => iso.map_rel_iff.mpr a⟩

theorem bound_iff_connected_regular : LargeDegreeBound ↔ ConnectedRegularBound := by
  constructor
  · rintro ⟨D, all⟩
    refine ⟨D, ?_⟩
    intro d V _ G _ large _ conn reg
    let _ := conn.nonempty
    have eq := IsRegularOfDegree.maxDegree_eq G reg
    have result := on_finite_vertices all G (large.trans_eq eq.symm)
    rwa [eq] at result
  · rintro ⟨Ds, sparse⟩
    obtain ⟨Dd, dense⟩ := dense_components
    refine bound_iff_sparse_regular.mpr ⟨max Dd Ds, ?_⟩
    intro d n G _ large _ reg
    obtain ⟨hd, hs⟩ := max_le_iff.mp large
    apply totalColoring_of_connected_regular G reg
    intro W _ H _ conn hH _
    rcases le_or_gt (Fintype.card W) (2 * d + 1) with small | big
    · exact dense d W H hd small conn hH
    · exact sparse d W H hs big conn hH

end TotalColoring

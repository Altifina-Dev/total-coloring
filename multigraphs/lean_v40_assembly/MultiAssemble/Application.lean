import MultiAssemble.Local
import MultiAssemble.Columns
import MultiAssemble.Estimates

/-! Apply the palette theorem on the two actual shores, including
the case where the two indices and the shores coincide. -/

namespace MultiTotal.Assemble

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype E] [DecidableEq C] {D : ℕ}
    (G : Graph V E) (H : Parts I V) (i : I) (F : V → Finset C)
    (e : C ≃ Fin (D+2)) (r : CoreScale) {row col : ℝ}

set_option maxHeartbeats 1300000 in
theorem application (mu : G.mu ≤ r.t) (left : (H.part i).Nonempty)
    (right : (H.part (H.opposite i)).Nonempty)
    (room : Room r (max (H.part i).card (H.part (H.opposite i)).card) row col)
    (a : Bounds G H i D F row col) (b : Bounds G H (H.opposite i) D F row col)
    (walks : let K := G.retain_shores (H.part i) (H.part (H.opposite i)) (fun x => (F x).image e)
      ∀ x y, K.shape.admissible x y →
        r.b * (K.shape.size : ℝ) ^ (r.length - 1) ≤ K.graph.namedWalkCount r.length x y) :
    (G.retain_shores (H.part i) (H.part (H.opposite i)) (fun x => (F x).image e)).Ready
      theorem_2_4 r := by
  have kept : G.across (H.part i) (H.part (H.opposite i)) = G.retainedPart H i := by
    ext x
    simp only [Graph.across,Graph.retainedPart,mem_filter]
    tauto
  have sep : H.part i = H.part (H.opposite i) ∨ Disjoint (H.part i) (H.part (H.opposite i)) := by
    by_cases h : i = H.opposite i
    · exact .inl (congrArg H.part h)
    exact .inr (H.disjoint _ _ h)
  refine G.shores_ready _ _ F e theorem_2_4 r mu left right sep room.order ?_ ?_ ?_ ?_
    (fun c => (a.missing c).trans room.col) (fun c => (b.missing c).trans room.col) walks
  · intro x hx
    rw [kept]
    rcases mem_union.mp hx with l|l
    · exact a.sizes x l
    exact (b.sizes x l).trans (by rw [G.retained_opposite H i])
  · intro eq
    obtain ⟨x,hx⟩ := left
    exact a.even (H.unique (eq ▸ hx) hx)
  · intro ne
    exact a.balance (fun h => ne (congrArg H.part h.symm))
  · intro x hx
    rw [Nat.cast_add,Nat.cast_ofNat]
    exact ((mem_union.mp hx).elim (a.rows x) (b.rows x)).trans room.row

end
end MultiTotal.Assemble

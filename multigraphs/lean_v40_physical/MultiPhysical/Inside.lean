import MultiPhysical.Zones
import MultiPhysical.Live

/-! A grouped shore has precisely the original vertices of that
shore as its preimage. Its incident names are original names, so
deleting the paired padding removes none of them. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d N : ℕ} {θ : ℝ} {C : Grouping P J}
    (B : Packing C G μ d θ)

theorem projected_shore (i : J) (w : Bool) (z : V ⊕ U) :
    B.project z ∈ B.shore U i w ↔ ∃ x ∈ (if w then C.L i else C.R i), z = .inl x := by
  rw [← B.side_filter]
  constructor
  · intro h
    obtain ⟨index,side⟩ := (B.mem_shore i w _).mp h
    obtain ⟨t,_,e⟩ := mem_map.mp ((B.mem_block i _).mpr index)
    obtain ⟨x,hx,rfl,_⟩ := (B.rep_iff i t z).mp e.symm
    rw [B.group hx] at side
    exact ⟨x,mem_filter.mpr ⟨hx,side⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,side⟩ := mem_filter.mp hx
    rw [B.group mem,B.mem_shore]
    exact ⟨rfl,side⟩

variable [Fintype V]

theorem group_left (N : ℕ) (i : J) (x : ↥(vertices C G N d)) :
    x ∈ (C.L i).map (orig C G N d) ↔ B.project x.val ∈ B.shore (C.Aux G N d) i true := by
  rw [projected_shore]
  exact mem_A C G N d (.inl i) x

theorem group_right (N : ℕ) (i : J) (x : ↥(vertices C G N d)) :
    x ∈ (C.R i).map (orig C G N d) ↔ B.project x.val ∈ B.shore (C.Aux G N d) i false := by
  rw [projected_shore]
  exact mem_B C G N d (.inl i) x

theorem group_stays (Q : G.PadGraphs C.pads N d) {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    (i : J) (w : Bool) (x : B.Point (C.Aux G N d)) (hx : x ∈ B.shore (C.Aux G N d) i w)
    (e : ↥(G.activePad P C.K C.opp Q)) (inc : ((C.support G Q reg).graph B).Inc x e) :
    e ∈ ground C G Q := by
  let S := C.support G Q reg
  let H := G.padHost C.pads Q
  have named : ∃ f, S.name f = e := by
    obtain ⟨t,_,rfl⟩ := mem_map.mp hx
    rcases inc with left | right
    · obtain ⟨z,hz,eq,_⟩ := (B.rep_iff i t (H.a e.val)).mp left
      exact S.exhaust (S.load i z hz) e (.inl eq)
    · obtain ⟨z,hz,eq,_⟩ := (B.rep_iff i t (H.b e.val)).mp right
      exact S.exhaust (S.load i z hz) e (.inr eq)
  obtain ⟨f,rfl⟩ := named
  apply (mem_kept _ _ _).mpr
  change H.a (S.name f).val ∈ vertices C G N d ∧ H.b (S.name f).val ∈ vertices C G N d
  rw [S.left,S.right]
  exact ⟨(mem_vertices _ _ _ _ _).mpr (.inr rfl),(mem_vertices _ _ _ _ _).mpr (.inr rfl)⟩

theorem group_away [Fintype J] (N : ℕ) [DecidableEq (B.Point (C.Aux G N d))]
    (i : J) (w : Bool) (x : B.Point (C.Aux G N d)) (hx : x ∈ B.shore (C.Aux G N d) i w)
    (j : Inputs.Paired C) : x ∉ Inputs.longSide B N j ∪ Inputs.shortSide B N j := by
  intro hit
  have pad := (mem_union.mp hit).elim (fun h => Inputs.left_pad B N j.val h)
    (fun h => Inputs.right_pad B N j.val h)
  have no := (B.mem_pad _).mp pad
  have eq := ((B.mem_shore i w x).mp hx).1.symm.trans no.1
  contradiction

end
end MultiTotal.Physical

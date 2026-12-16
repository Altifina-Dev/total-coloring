import MultiPhysical.Host
import MultiPhysical.Sides
import MultiBalance.StripGeometry
import MultiInputs.Paired

/-! On every live fiber, all active names survive the deletion
of paired padding and no fresh virtual pair was present. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host Prepare
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    [DecidableEq V] {μ d N : ℕ} {θ : ℝ} {C : Grouping P J}
    (B : Packing C G μ d θ) (Q : G.PadGraphs C.pads N d)

abbrev activeGraph (C : Grouping P J) (G : Graph V E) (Q : G.PadGraphs C.pads N d) :=
  (G.padHost C.pads Q).spanning (G.activePad P C.K C.opp Q)

abbrev ground (C : Grouping P J) (G : Graph V E) (Q : G.PadGraphs C.pads N d) :=
  kept (activeGraph C G Q) (vertices C G N d)

theorem stays (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (x : ↥(vertices C G N d)) (hx : x ∈ live C G N d) (e : ↥(G.activePad P C.K C.opp Q))
    (inc : (activeGraph C G Q).Inc x.val e) : e ∈ ground C G Q := by
  have a := (mem_live C G N d x).mp hx
  obtain ⟨l,r⟩ := Stage.keep_live G C.pads Q (G.activePad P C.K C.opp Q) ⊥ pads
    (fun _ _ h => False.elim h) a.1 (e := .inl e) inc
  exact (mem_kept _ _ _).mpr ⟨(mem_vertices _ _ _ _ _).mpr l,(mem_vertices _ _ _ _ _).mpr r⟩

variable [DecidableEq (B.Point (C.Aux G N d))]

theorem live_away (x : B.Point (C.Aux G N d))
    (hx : x ∈ (live C G N d).image (fun v => B.project v.val)) (i : Inputs.Paired C) :
    x ∉ Inputs.longSide B N i ∪ Inputs.shortSide B N i := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  intro mem
  have hit := (Inputs.union_eq B N i.val) ▸
    (show B.project v.val ∈ Inputs.left B N i.val ∪ Inputs.right B N i.val from mem)
  obtain ⟨u,_,eq⟩ := mem_map.mp hit
  obtain ⟨act,off⟩ := (mem_live C G N d v).mp hv
  exact i.property ((Stage.mem_live G C.pads).mp act i.val
    (mem_map.mpr ⟨u,mem_univ _,B.isolated off _ eq⟩))

omit [DecidableEq (B.Point (C.Aux G N d))] in
theorem projected_inj (N : ℕ) :
    Set.InjOn (fun x : ↥(vertices C G N d) => B.project x.val) (↑(live C G N d) : Set _) :=
  fun _ _ _ hy eq => iso B N _ hy _ eq

theorem projected_stays {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (x : B.Point (C.Aux G N d))
    (hx : x ∈ (live C G N d).image (fun v => B.project v.val))
    (e : ↥(G.activePad P C.K C.opp Q)) (inc : ((C.support G Q reg).graph B).Inc x e) :
    e ∈ ground C G Q := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  have off := ((mem_live C G N d v).mp hv).2
  exact stays Q pads v hv e (inc.imp (B.isolated off _) (B.isolated off _))

end
end MultiTotal.Physical

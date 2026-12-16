import MultiCopies.Base
import MultiComparison.Numeric

/-!
Copy all cells, including their assigned exterior vertices. Extra
edge names may carry their own labels, but neither the initial set
of edges nor the reserved edges contain such a name.
-/

namespace MultiTotal.Layers

open Finset Division
open scoped Classical
noncomputable section

variable {V E K F J C : Type} {G : Graph V E} {p : ℕ} [Fintype K]

section Plan

variable (P : Plan G J p) (H : Graph (K × V) F) (real : F → Prop)
    (lab : (K × V) → F → Fin p → Bool)

def plan : Plan (graph G H) (K × J) p where
  X := univ ×ˢ P.X
  W := univ ×ˢ P.W
  sep := disjoint_left.mpr fun _ a b =>
    disjoint_left.mp P.sep (mem_product.mp a).2 (mem_product.mp b).2
  cell x := (P.cell x.2).map (fun i => (x.1,i))
  cells := by
    rintro ⟨k,x⟩
    simp [P.cells]
  side x := P.side x.2
  realEdge := Sum.elim (fun q => P.realEdge q.2) real
  lab x := Sum.elim (fun q => P.lab x.2 q.2) (lab x)
  R := copies K F P.R
  u := Sum.elim (fun q => (q.1,P.u q.2)) H.a
  v := Sum.elim (fun q => (q.1,P.v q.2)) H.b
  reserve := by
    rintro (⟨k,e⟩ | f) he
    · obtain ⟨join,hu,hx,hw,hc,hs,hr⟩ := P.reserve e ((inl_mem_copies F P.R k e).mp he)
      refine ⟨?_, mem_product.mpr ⟨mem_univ _,hu⟩,
        fun h => hx (mem_product.mp h).2, fun h => hw (mem_product.mp h).2,
        congrArg (fun q : Option J => q.map (fun i => (k,i))) hc, hs, hr⟩
      change (graph G H).Joins (.inl (k,e)) (k,P.u e) (k,P.v e)
      rcases join with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [Graph.Joins,a,b]
    · exact (inr_notMem_copies K P.R f he).elim

@[simp] theorem plan_cell_some (k j : K) (x : V) (i : J) :
    (plan P H real lab).cell (k,x) = some (j,i) ↔ k = j ∧ P.cell x = some i := by
  cases h : P.cell x <;> simp [plan,h]

@[simp] theorem plan_X (k : K) (x : V) : (k,x) ∈ (plan P H real lab).X ↔ x ∈ P.X := by
  simp [plan]

@[simp] theorem plan_W (k : K) (x : V) : (k,x) ∈ (plan P H real lab).W ↔ x ∈ P.W := by
  simp [plan]

end Plan

variable {P : Plan G J p} (T : Frame P C) (H : Graph (K × V) F) (real : F → Prop)
    (lab : (K × V) → F → Fin p → Bool) (virt : Finset F)

def frame : Frame (plan P H real lab) (K × C) where
  tag x := (x.1,T.tag x.2)
  A := copies K F T.A
  pad := univ ×ˢ T.pad
  virtual := (univ ×ˢ T.virtual).disjSum virt
  size i := T.size i.2
  D := T.D
  n := T.n
  μ := T.μ
  g := T.g
  ε := T.ε
  a := T.a
  l := T.l
  h := T.h
  cap := T.cap
  wide := T.wide
  close := T.close

theorem frame_values {N j : ℕ} {b η β : ℝ} (h : T.Values N j b η β) :
    (frame T H real lab virt).Values N j b η β :=
  ⟨h.size,h.error,h.signed,h.links,h.high,h.cap,h.wide,h.close⟩

end
end MultiTotal.Layers

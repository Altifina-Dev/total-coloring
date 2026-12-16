import MultiPhysical.Private
import MultiPhysical.Paired
import MultiAccounting.Conclusion
import MultiAccounting.Cancel

/-! On each padding block only virtual names cross the two shores.
Private pairs avoid the block altogether, and the short shore has
no incidences among the remaining nonvirtual names. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host Inputs Restriction
open scoped Classical
noncomputable section

section

variable {V E I J C : Type} {t p : ℕ} {G : Graph V E} {P : Division.Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] {T : Division.Frame P C}
    {L Z : I → Finset V} {A : Finset E}
    {M : Fin t → Finset E} {D F : Fin t → Finset (V × V)}
    (h : Family T L Z A M D F) (K Z' : Finset E)

private theorem across_of (U W : Finset V)
    (regU : U ⊆ P.X ∪ P.W) (regW : W ⊆ P.X ∪ P.W)
    (crossing : ∀ e ∉ Z', (G.a e ∈ U ↔ G.b e ∈ W) ∧ (G.a e ∈ W ↔ G.b e ∈ U)) :
    GroupBalance.Across (unionGraph h K) U W (mask (cut M K) D (emptyPairs V t) Z') := by
  rintro ⟨c,e | e | e⟩ out
  · have nv : e.val ∉ Z' :=
      fun mem => out ((mem_mask _ _ _ _).mpr ⟨c,e,rfl,mem⟩)
    obtain ⟨a,b⟩ := crossing e.val nv
    change (G.a e.val ∈ U ∧ G.b e.val ∈ W) ∨ (G.a e.val ∈ W ∧ G.b e.val ∈ U) ∨
      (G.a e.val ∉ U ∪ W ∧ G.b e.val ∉ U ∪ W)
    simp only [mem_union]
    tauto
  · have off (x : V) (hx : e.val.1 = x ∨ e.val.2 = x) : x ∉ U ∪ W := by
      intro hit
      have reg := (mem_union.mp hit).elim (fun hu => regU hu) (fun hw => regW hw)
      have eq := Iteration.pairStar_regular (T := T) (h.pairs c) x reg
      have mem : e.val ∈ Iteration.pairStar (D c) x := mem_filter.mpr ⟨e.property,hx⟩
      rw [eq] at mem
      exact notMem_empty _ mem
    exact .inr (.inr ⟨off e.val.1 (.inl rfl),off e.val.2 (.inr rfl)⟩)
  · exact (notMem_empty _ e.property).elim

private theorem no_short (W : Finset V) (zero : ∀ e ∈ Z', ∀ x ∈ W, ¬ G.Inc x e) :
    ∀ e ∈ mask (cut M K) D (emptyPairs V t) Z', ∀ x ∈ W, ¬ (unionGraph h K).Inc x e := by
  intro e he
  obtain ⟨c,a,rfl,mem⟩ := (mem_mask (cut M K) D (emptyPairs V t) Z').mp he
  exact zero a.val mem

end

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    {μ d N p t : ℕ} {θ δ η b : ℝ} {C : Grouping P J}

def nonvirt (C : Grouping P J) (G : Graph V E) (Q : G.PadGraphs C.pads N d) :
    Finset ↥(G.activePad P C.K C.opp Q) :=
  univ.filter fun e => e.val ∉ G.virt C.pads Q

theorem original_nonvirt (C : Grouping P J) (G : Graph V E) (Q : G.PadGraphs C.pads N d) :
    univ.map (G.activeOriginal P C.K C.opp Q) ⊆ nonvirt C G Q := by
  intro e he
  obtain ⟨a,_,rfl⟩ := mem_map.mp he
  exact mem_filter.mpr ⟨mem_univ _,G.virt_left C.pads Q _⟩

variable [DecidableEq V] {B : Packing C G μ d θ} [Fintype J] {Q : G.PadGraphs C.pads N d}
    {reg : ∀ x, (G.padHost C.pads Q).deg x = d}
    [DecidableEq (G.padHost C.pads Q).EdgeType]
    (R : Setup B (C.support G Q reg) p)
    {X : Finset (Finset (B.Point (C.Aux G N d)))} {O : Finset ↥(G.activePad P C.K C.opp Q)}
    {M : Fin t → Finset ↥(G.activePad P C.K C.opp Q)}
    {D F : Fin t → Finset (B.Point (C.Aux G N d) × B.Point (C.Aux G N d))}
    (h : Estimates R.frame (longSide B N) (shortSide B N) (left B N) (right B N)
      X R.neighborhoods O N δ η b M D F)

local notation "K" => ground C G Q
local notation "D₀" => mask (cut M K) D (emptyPairs _ t) (nonvirt C G Q)

theorem nonvirt_iff (virt : R.W = G.virt C.pads Q) (e : ↥(G.activePad P C.K C.opp Q)) :
    e ∈ nonvirt C G Q ↔ e ∉ R.frame.virtual := by
  change _ ↔ e ∉ Padding.virtual (G.activePad P C.K C.opp Q) R.W
  rw [virt]
  simp [nonvirt,Padding.virtual]

theorem padding_across (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (virt : R.W = G.virt C.pads Q) (i : C.K) :
    GroupBalance.Across (unionGraph h.family K) (left B N i) (right B N i) D₀ := by
  have regular : R.frame.pad ⊆ R.plan.X ∪ R.plan.W := R.pad_sub.trans subset_union_left
  refine across_of h.family K (nonvirt C G Q) (left B N i) (right B N i)
    ((left_pad B N i).trans regular) ((right_pad B N i).trans regular) ?_
  intro e off
  refine Inputs.opp R virt pads i e (mem_univ _) ?_
  exact fun away => off ((nonvirt_iff R virt e).mpr (mem_sdiff.mp away).2)

theorem padding_short (virt : R.W = G.virt C.pads Q) (i : C.K) :
    ∀ e ∈ D₀, ∀ x ∈ right B N i, ¬ (unionGraph h.family K).Inc x e := by
  refine no_short h.family K (nonvirt C G Q) (right B N i) ?_
  intro e he x hx inc
  have zero := Accounting.short_empty (A := univ) R virt i x hx
  exact (not_nonempty_iff_eq_empty.mpr zero)
    ⟨e,(Graph.mem_star _).mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (nonvirt_iff R virt e).mp he⟩,inc⟩⟩

end
end MultiTotal.Physical

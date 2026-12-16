import MultiAccounting.Boundary
import MultiPhysical.Live
import MultiPhysical.Thin

/-! The boundary counts use precisely the original names on each
ungrouped part. On a paired part every surviving name at an original
vertex is of this form. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype V] [Fintype E]
    {μ d N t : ℕ} {θ : ℝ} {C : Grouping P J}

def base (C : Grouping P J) (G : Graph V E) (Q : G.PadGraphs C.pads N d) :
    Finset ↥(G.activePad P C.K C.opp Q) :=
  univ.map (G.activeOriginal P C.K C.opp Q)

theorem base_sub (C : Grouping P J) (G : Graph V E) (Q : G.PadGraphs C.pads N d) :
    base C G Q ⊆ ground C G Q := by
  intro e he
  obtain ⟨a,_,rfl⟩ := mem_map.mp he
  exact (mem_kept _ _ _).mpr ⟨(mem_vertices _ _ _ _ _).mpr (.inr rfl),
    (mem_vertices _ _ _ _ _).mpr (.inr rfl)⟩

theorem boundary_le (C : Grouping P J) (G : Graph V E) (Q : G.PadGraphs C.pads N d)
    (M : Fin t → Finset ↥(G.activePad P C.K C.opp Q))
    (dis : Pairwise fun c j => Disjoint (M c) (M j)) (dp : 0 < d) (i : C.K) :
    Accounting.boundaryHits C G Q M i ≤ Inputs.weight C G d i * (d:ℝ)^2 := by
  rw [Inputs.weight,div_mul_cancel₀ _ (by positivity),Accounting.boundaryHits,
    Restriction.hits,sum_comm,Graph.partLoad,Nat.cast_sum]
  refine sum_le_sum fun x _ => ?_
  let S (c : Fin t) := G.star (Accounting.actualNames C G Q (M c)) x
  have hit {c : Fin t} {e : E} (he : e ∈ S c) :=
    (Accounting.mem_actualNames C G Q (M c) e).mp (G.mem_star.mp he).1
  have pair : (↑(univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint S := by
    intro c _ k _ ne
    refine disjoint_left.mpr fun e he he' => ?_
    obtain ⟨_,m⟩ := hit he
    obtain ⟨_,m'⟩ := hit he'
    exact disjoint_left.mp (dis ne) m m'
  change (∑ c, ((S c).card : ℝ)) ≤ _
  rw [← Nat.cast_sum, ← card_biUnion pair,Nat.cast_le]
  apply card_le_card
  intro e he
  obtain ⟨c,_,hc⟩ := mem_biUnion.mp he
  obtain ⟨mem,_⟩ := hit hc
  exact G.mem_star.mpr ⟨G.keptEdges_subParts P C.K C.opp mem,(G.mem_star.mp hc).2⟩

variable [DecidableEq V] (B : Packing C G μ d θ) (Q : G.PadGraphs C.pads N d)
    (reg : ∀ x, (G.padHost C.pads Q).deg x = d)
    (M : Fin t → Finset ↥(G.activePad P C.K C.opp Q))

set_option maxHeartbeats 1500000 in
theorem projected_star (i : C.K) (c : Fin t) (x : V) (hx : x ∈ P.part i.val) :
    (G.star (Accounting.actualNames C G Q (M c)) x).card =
      (((C.support G Q reg).graph B).star (cut (cut M (ground C G Q)) (base C G Q) c)
        (B.project (.inl x))).card := by
  have off : ¬ C.inside (.inl x : V ⊕ C.Aux G N d) := part_off i hx
  rw [Accounting.actualNames,Graph.star,filter_map,card_map]
  apply card_bij (fun e _ => G.activeOriginal P C.K C.opp Q e)
  · intro a ha
    simp only [mem_filter] at ha
    obtain ⟨⟨_,mem⟩,inc⟩ := ha
    have old : G.activeOriginal P C.K C.opp Q a ∈ base C G Q :=
      mem_map.mpr ⟨a,mem_univ _,rfl⟩
    refine (Graph.mem_star _).mpr
      ⟨mem_cut.mpr ⟨mem_cut.mpr ⟨mem,base_sub C G Q old⟩,old⟩,?_⟩
    have raw := (G.activeOriginal_inc P C.K C.opp Q x a).mpr inc
    exact raw.imp (congrArg B.project) (congrArg B.project)
  · exact fun _ _ _ _ eq => (G.activeOriginal P C.K C.opp Q).injective eq
  · intro e he
    obtain ⟨mem,inc⟩ := (Graph.mem_star _).mp he
    obtain ⟨both,inBase⟩ := mem_cut.mp mem
    obtain ⟨a,_,rfl⟩ := mem_map.mp inBase
    have raw : (G.padHost C.pads Q).Inc (.inl x) (G.activeOriginal P C.K C.opp Q a).val :=
      inc.imp (B.isolated off _) (B.isolated off _)
    exact ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_cut.mp both).1⟩,
      (G.activeOriginal_inc P C.K C.opp Q x a).mp raw⟩,rfl⟩

variable [DecidableEq (B.Point (C.Aux G N d))]

theorem boundary_hits (i : C.K) :
    Accounting.boundaryHits C G Q M i =
      Restriction.hits ((C.support G Q reg).graph B)
        (cut (cut M (ground C G Q)) (base C G Q)) (original B (C.Aux G N d) i.val) := by
  unfold Accounting.boundaryHits Restriction.hits
  refine sum_congr rfl fun c _ => ?_
  have inj : Set.InjOn (fun x => B.project (.inl x : V ⊕ C.Aux G N d))
      (↑(P.part i.val) : Set V) :=
    fun _ _ _ hy eq => Sum.inl.inj (B.isolated (part_off i hy) _ eq)
  rw [original,sum_image inj]
  refine sum_congr rfl fun x hx => ?_
  exact congrArg Nat.cast (projected_star B Q reg M i c x hx)

set_option maxHeartbeats 1500000 in
theorem paired_base (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))
    (i : C.K) (pair : C.pads.opposite i ≠ i)
    (x : B.Point (C.Aux G N d)) (hx : x ∈ original B (C.Aux G N d) i.val)
    (e : ↥(G.activePad P C.K C.opp Q)) (he : e ∈ ground C G Q)
    (inc : ((C.support G Q reg).graph B).Inc x e) : e ∈ base C G Q := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have off : ¬ C.inside (.inl y : V ⊕ C.Aux G N d) := part_off i hy
  have raw : (activeGraph C G Q).Inc (.inl y) e :=
    inc.imp (B.isolated off _) (B.isolated off _)
  have hk := Stage.keep_paired G C.pads Q (G.activePad P C.K C.opp Q) ⊥ pads
    (fun _ _ h => False.elim h) pair (show y ∈ C.pads.part i from hy) (e := .inl e) raw
  obtain ⟨l,r⟩ := (mem_kept _ _ _).mp he
  have nonvirt := hk.mp ⟨(mem_vertices _ _ _ _ _).mp l,(mem_vertices _ _ _ _ _).mp r⟩
  obtain ⟨a,eq,left⟩ := (Stage.base_mem G C.pads Q (G.activePad P C.K C.opp Q) ⊥).mp nonvirt
  have same := Sum.inl.inj eq
  subst a
  have real : G.hostReal C.pads Q e.val := by
    by_contra no
    have mem : e.val ∈ ((G.padHost C.pads Q).star (G.activePad P C.K C.opp Q)
        (.inl y)).filter (fun z => ¬ G.hostReal C.pads Q z) :=
      mem_filter.mpr ⟨(G.padHost C.pads Q).mem_star.mpr ⟨e.property,raw⟩,no⟩
    rw [G.hostReal_complement] at mem
    have right := (mem_filter.mp mem).2
    rcases e with ⟨a|a,_⟩
    · cases right
    · cases left
  rcases e with ⟨(f | f) | f,hf⟩
  · let g : G.keptEdges P := ⟨f.val,(G.activePad_original P C.K C.opp Q f).mp hf⟩
    exact mem_map.mpr ⟨g,mem_univ _,rfl⟩
  · exact False.elim real
  · exact False.elim real

end
end MultiTotal.Physical

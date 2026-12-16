import MultiRegions.Outside

/-! Lift original edge names into the restored graph. At every vertex
outside the ordinary padding region this gives a bijection of stars,
including all parallel copies. -/

namespace MultiTotal.Regions

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    (C : Grouping P J) (G : Graph V E) {N d : ℕ} (Q : G.PadGraphs C.pads N d)

local notation "T" => vertices C G N d
local notation "O" => ordinary C G N d
local notation "v" => orig C G N d
local notation "H" => expanded C G Q
local notation "A" => activeGraph C G Q

private def old (q : G.keptEdges P) : ↥(ground C G Q) :=
  ⟨G.activeOriginal P C.K C.opp Q q,base_sub C G Q (mem_map.mpr ⟨q,mem_univ _,rfl⟩)⟩

private def send (e : E) : Physical.Edge A T E :=
  if he : e ∈ G.keptEdges P then .inl (old C G Q ⟨e,he⟩) else .inr e

def lift : E ↪ Physical.Edge A T E where
  toFun := send C G Q
  inj' := by
    intro a b eq
    unfold send at eq
    split at eq <;> split at eq
    · exact congrArg Subtype.val ((G.activeOriginal P C.K C.opp Q).injective
        (congrArg Subtype.val (Sum.inl.inj eq)))
    · contradiction
    · contradiction
    · exact Sum.inr.inj eq

theorem lift_a (e : E) : (H).a (lift C G Q e) = v (G.a e) := by
  change (H).a (send C G Q e) = _
  unfold send
  split <;> rfl

theorem lift_b (e : E) : (H).b (lift C G Q e) = v (G.b e) := by
  change (H).b (send C G Q e) = _
  unfold send
  split <;> rfl

theorem lift_inc (y : V) (e : E) : (H).Inc (v y) (lift C G Q e) ↔ G.Inc y e := by
  rw [Inc,lift_a,lift_b]
  exact ⟨fun h => h.imp (fun eq => (v).injective eq) (fun eq => (v).injective eq),
    fun h => h.imp (congrArg v) (congrArg v)⟩

variable [DecidableEq E] [DecidableEq (G.padHost C.pads Q).EdgeType]

theorem lift_mem (e : E) : lift C G Q e ∈ restored C G Q := by
  change send C G Q e ∈ _
  unfold send
  split
  · exact mem_union_left _ ((mem_select A T _ _).mpr (mem_univ _))
  · rename_i he
    exact mem_union_right _ (mem_map.mpr ⟨e,mem_compl.mpr he,rfl⟩)

variable [DecidableEq V] (pads : ∀ i, PadSpec N d (G.padDemand C.pads N d i) (Q i))

include pads

theorem lift_incident (x : ↥T) (hx : x ∉ O) (e : Physical.Edge A T E)
    (he : e ∈ restored C G Q) (inc : (H).Inc x e) : ∃ f : E, lift C G Q f = e := by
  rcases mem_union.mp he with actual | extra
  · obtain ⟨z,_,rfl⟩ := (selected A T _ _).mp actual
    have raw : (A).Inc x.val z.val := inc.imp (congrArg Subtype.val) (congrArg Subtype.val)
    have mem := (outside_base C G Q pads x hx z.val raw).mp z.property
    obtain ⟨q,_,eq⟩ := mem_map.mp mem
    refine ⟨q.val,?_⟩
    change send C G Q q.val = _
    rw [send,dite_eq_left q.property]
    exact congrArg Sum.inl (show old C G Q q = z from Subtype.ext eq)
  · obtain ⟨f,hf,rfl⟩ := mem_map.mp extra
    refine ⟨f,?_⟩
    change send C G Q f = Sum.inr f
    exact dite_eq_right (mem_compl.mp hf)

theorem lift_surj (e : Physical.Edge A T E) (he : e ∈ restored C G Q)
    (ha : (H).a e ∉ O) : ∃ f : E, lift C G Q f = e :=
  lift_incident C G Q pads _ ha e he (.inl rfl)

theorem star_restored (y : V) (hy : v y ∉ O) :
    (H).star (restored C G Q) (v y) = (G.star univ y).map (lift C G Q) := by
  ext e
  constructor
  · intro he
    obtain ⟨mem,inc⟩ := (H).mem_star.mp he
    obtain ⟨q,rfl⟩ := lift_incident C G Q pads _ hy e mem inc
    exact mem_map.mpr ⟨q,G.mem_star.mpr ⟨mem_univ _,(lift_inc C G Q y q).mp inc⟩,rfl⟩
  · intro he
    obtain ⟨q,hq,rfl⟩ := mem_map.mp he
    exact (H).mem_star.mpr ⟨lift_mem C G Q q,(lift_inc C G Q y q).mpr (G.mem_star.mp hq).2⟩

theorem restore_regular (reg : ∀ y, G.deg y = d) (x : ↥T) (hx : x ∉ O) :
    ((H).star (restored C G Q) x).card = d := by
  obtain ⟨y,rfl,_⟩ := outside C G x hx
  rw [star_restored C G Q pads y hx,card_map]
  exact reg y

end
end MultiTotal.Regions

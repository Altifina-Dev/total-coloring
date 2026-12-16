import MultiStages.NeighborhoodProjection
import MultiStages.NeighborhoodHost
import MultiStages.FirstData

/-! The neighborhood tests in v40 range over the exterior and ordinary
padding graphs. First keep just their original vertices. Added vertices
will have zero charge, except for the distinct short targets. -/

namespace MultiTotal.Protect

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I T : Type} (P : Parts I V) (d : ℕ)

def underPart (i : I) := P.opposite i = i ∧ 2*(P.part i).card < d+2

abbrev ShortIndex := {i : I // underPart P d i}

def pieces (i : ShortIndex P d) := P.part i.val

theorem pieces_disjoint (i j : ShortIndex P d) (ne : i ≠ j) :
    Disjoint (pieces P d i) (pieces P d j) :=
  P.disjoint i.val j.val (fun h => ne (Subtype.ext h))

variable [Fintype I] [Fintype V]

def receivers := univ.biUnion (pieces P d)

omit [Fintype V] in
theorem receivers_iff (y : V) :
    y ∈ receivers P d ↔ ∃ i, P.opposite i = i ∧ 2*(P.part i).card < d+2 ∧ y ∈ P.part i := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact ⟨i.val,i.property.1,i.property.2,hi⟩
  · rintro ⟨i,fix,small,hit⟩
    exact mem_biUnion.mpr ⟨⟨i,fix,small⟩,mem_univ _,hit⟩

def ordinary := univ.filter fun x => ∀ i, x ∈ P.part i → P.opposite i = i

theorem ordinary_iff (x : V) :
    x ∈ ordinary P ↔ ∀ i, x ∈ P.part i → P.opposite i = i := by
  simp [ordinary]

theorem receivers_sub : receivers P d ⊆ ordinary P := by
  intro y hy
  obtain ⟨i,fix,_,hit⟩ := (receivers_iff P d y).mp hy
  exact (ordinary_iff P y).mpr fun j hj => P.unique hit hj ▸ fix

variable [Fintype E] (G : Graph V E) (θ : ℝ)

def high := (ordinary P \ receivers P d).filter fun x => θ*d ≤ G.edgeTo (receivers P d) x
def low := (ordinary P \ receivers P d) \ high P d G θ

theorem high_out {x : V} (h : x ∈ high P d G θ) : ∀ i, x ∉ pieces P d i := by
  intro i hi
  exact (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)

theorem low_out {x : V} (h : x ∈ low P d G θ) : ∀ i, x ∉ pieces P d i := by
  intro i hi
  exact (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)

theorem low_few {x : V} (h : x ∈ low P d G θ) : G.edgeTo (receivers P d) x ≤ θ*d := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  exact (not_le.mp (fun t => b (mem_filter.mpr ⟨a,t⟩))).le

variable (ι : V ↪ T)

def originals (U : Finset T) := univ.filter fun x => ι x ∈ U

omit [Fintype E] [Fintype I] in
theorem original_size (U : Finset T) : (originals ι U).card ≤ U.card := by
  rw [← card_map ι]
  apply card_le_card
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  exact (mem_filter.mp hy).2

omit [Fintype E] [Fintype I] in
theorem original_load {K : Type} [Fintype K] (X : K → Finset T) (x : V) :
    (univ.filter fun k => x ∈ originals ι (X k)).card =
      (univ.filter fun k => ι x ∈ X k).card := by
  congr 1
  ext
  simp [originals]

end
end MultiTotal.Protect

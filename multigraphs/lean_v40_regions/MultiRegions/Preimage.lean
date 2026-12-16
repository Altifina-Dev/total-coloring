import MultiRegions.Outside

/-! Removing ordinary padding leaves only original vertices.
The live part of a remaining set consists exactly of the original
exterior vertices, and complete mixed cores pull back to full parts. -/

namespace MultiTotal.Regions

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E] [DecidableEq V]
    (C : Grouping P J) (G : Graph V E) {N d : ℕ}

local notation "v" => orig C G N d

theorem full_preimage (T : Finset ↥(vertices C G N d)) (off : Disjoint T (ordinary C G N d))
    (whole : ∀ i, cores C G N d i ⊆ T ∨ Disjoint (cores C G N d i) T) :
    ∃ U : Finset V, T = U.map v ∧
      (∀ i ∈ (mixed C).K, Disjoint U (P.part i)) ∧
      (∀ i, (mixed C).body i ⊆ U ∨ Disjoint ((mixed C).body i) U) ∧
      T ∩ live C G N d = (U.filter P.exterior).map v := by
  let U := univ.filter fun x => v x ∈ T
  have mem (x) : x ∈ U ↔ v x ∈ T := mem_filter.trans (and_iff_right (mem_univ _))
  have avoid (i) (hi : i ∈ (mixed C).K) : Disjoint U (P.part i) := by
    refine disjoint_left.mpr fun x hx hit => disjoint_left.mp off ((mem x).mp hx) ?_
    exact (orig_ordinary C G x).mpr ⟨i,hi,hit⟩
  refine ⟨U,?_,avoid,?_,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨y,rfl,_⟩ := Regions.outside C G x (disjoint_left.mp off hx)
      exact mem_map.mpr ⟨y,(mem y).mpr hx,rfl⟩
    intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact (mem y).mp hy
  · intro i
    have mapped (x) (hx : x ∈ (mixed C).body i) : v x ∈ cores C G N d i := by
      rw [cores,Physical.union_eq]
      exact mem_map.mpr ⟨x,hx,rfl⟩
    rcases whole i with sub | dis
    · exact .inl fun x hx => (mem x).mpr (sub (mapped x hx))
    exact .inr (disjoint_left.mpr fun x hx hy => disjoint_left.mp dis
      (mapped x hx) ((mem x).mp hy))
  · ext x
    constructor
    · intro hx
      obtain ⟨ht,hl⟩ := mem_inter.mp hx
      obtain ⟨y,rfl,out⟩ := Regions.outside C G x (disjoint_left.mp off ht)
      have vis := (orig_live_iff C G N d y).mp hl
      exact mem_map.mpr ⟨y,mem_filter.mpr ⟨(mem y).mpr ht,fun i hi => out i (vis i hi) hi⟩,rfl⟩
    intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    obtain ⟨memU,ext⟩ := mem_filter.mp hy
    exact mem_inter.mpr ⟨(mem y).mp memU,exterior_live C G N d y ext⟩

end
end MultiTotal.Regions

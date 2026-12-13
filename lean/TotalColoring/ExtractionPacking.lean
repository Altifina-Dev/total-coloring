import TotalColoring.ExtractionDense

/-!
# Maximizing the covered order

A set that meets a chosen core must include that whole core for the
exchange argument. If this condition holds, discard the cores inside
the set and repack it. The original maximum forces every new packing
to miss at least as many vertices there as the old one missed.
-/

namespace TotalColoring.Extraction

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} {Y U : Finset V} {admit : Finset V → Prop}
  {P Q : Finset (Finset V)}

/-- The vertex set covered by a packing. -/
def covered (P : Finset (Finset V)) := P.biUnion id

theorem mem_covered {x : V} : x ∈ covered P ↔ ∃ W ∈ P, x ∈ W := mem_biUnion

structure Packing (admit : Finset V → Prop) (Y : Finset V) (P : Finset (Finset V)) : Prop where
  disjoint : (P : Set (Finset V)).PairwiseDisjoint id
  inside : ∀ W ∈ P, W ⊆ Y
  valid : ∀ W ∈ P, admit W

def Maximum (admit : Finset V → Prop) (Y : Finset V) (P : Finset (Finset V)) :=
  Packing admit Y P ∧ ∀ Q, Packing admit Y Q → (covered Q).card ≤ (covered P).card

theorem exists_maximum [Fintype V] (admit : Finset V → Prop) (Y : Finset V) :
    ∃ P, Maximum admit Y P := by
  let choices := univ.filter (Packing admit Y)
  have empty : Packing admit Y ∅ := ⟨by simp, by simp, by simp⟩
  have ne : choices.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, empty⟩⟩
  obtain ⟨R, hr, best⟩ := exists_max_image choices (fun R => (covered R).card) ne
  exact ⟨R, (mem_filter.mp hr).2, fun T ht => best T (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩

theorem Packing.subset (h : Packing admit Y P) : covered P ⊆ Y := by
  intro x hx
  obtain ⟨W, hw, hx⟩ := mem_covered.mp hx
  exact h.inside W hw hx

theorem Packing.volume (h : Packing admit Y P) : (covered P).card = ∑ W ∈ P, W.card :=
  card_biUnion h.disjoint

/-- No partial intersection with the pack is allowed at this step. -/
def Whole (P : Finset (Finset V)) (U : Finset V) :=
  ∀ W ∈ P, Disjoint U W ∨ W ⊆ U

theorem Maximum.exchange (maximal : Maximum admit Y P) (sub : U ⊆ Y)
    (full : Whole P U) (new : Packing admit U Q) :
    (U \ covered P).card + (covered Q).card ≤ U.card := by
  let R := P.filter fun W => Disjoint U W
  have gone (W : Finset V) (hw : W ∈ R) : Disjoint U W := (mem_filter.mp hw).2
  have old {W : Finset V} (hw : W ∈ R) : W ∈ P := (mem_filter.mp hw).1
  have sep {W Z : Finset V} (hw : W ∈ R) (hz : Z ∈ Q) : Disjoint W Z :=
    (gone W hw).symm.mono_right (new.inside Z hz)
  have valid : Packing admit Y (R ∪ Q) := by
    constructor
    · intro W hw Z hz neq
      rcases mem_union.mp hw with rw | qw <;> rcases mem_union.mp hz with rz | qz
      · exact maximal.1.disjoint (old rw) (old rz) neq
      · exact sep rw qz
      · exact (sep rz qw).symm
      · exact new.disjoint qw qz neq
    · intro W hw
      rcases mem_union.mp hw with hr | hq
      · exact maximal.1.inside W (old hr)
      · exact (new.inside W hq).trans sub
    · intro W hw
      rcases mem_union.mp hw with hr | hq
      · exact maximal.1.valid W (old hr)
      · exact new.valid W hq
  have kept_eq : covered R = covered P \ U := by
    ext x
    constructor
    · intro hx
      obtain ⟨W, hw, hin⟩ := mem_covered.mp hx
      exact mem_sdiff.mpr ⟨mem_covered.mpr ⟨W, old hw, hin⟩, disjoint_right.mp (gone W hw) hin⟩
    · intro hx
      obtain ⟨hP, out⟩ := mem_sdiff.mp hx
      obtain ⟨W, hw, hin⟩ := mem_covered.mp hP
      have dis := (full W hw).resolve_right (fun hs => out (hs hin))
      exact mem_covered.mpr ⟨W, mem_filter.mpr ⟨hw, dis⟩, hin⟩
  have combine : covered (R ∪ Q) = (covered P \ U) ∪ covered Q := by
    rw [← kept_eq]
    ext x
    simp only [mem_covered, mem_union]
    aesop
  have bound := maximal.2 _ valid
  rw [combine, card_union_of_disjoint (sdiff_disjoint.mono_right new.subset)] at bound
  have left := card_inter_add_card_sdiff (covered P) U
  have right := card_inter_add_card_sdiff U (covered P)
  rw [inter_comm U (covered P)] at right
  omega

/-- Relabel all cores along one injection of the surviving vertices.
Both disjointness and the total covered order are preserved. -/
theorem packing_map {W : Type} (f : W ↪ V) (R : Finset (Finset W))
    (dis : (R : Set (Finset W)).PairwiseDisjoint id)
    (inside : ∀ x, f x ∈ U) (good : ∀ S ∈ R, admit (S.map f)) :
    ∃ Q : Finset (Finset V), Packing admit U Q ∧ (covered Q).card = ∑ S ∈ R, S.card := by
  let Q := R.image fun S => S.map f
  have eq : covered Q = (covered R).map f := by
    ext x
    simp only [mem_covered, Q, mem_image, mem_map]
    aesop
  refine ⟨Q, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro A ha B hb ne
    obtain ⟨S, hs, rfl⟩ := mem_image.mp ha
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hb
    refine disjoint_left.mpr fun x h1 h2 => ?_
    obtain ⟨u, hu, rfl⟩ := mem_map.mp h1
    obtain ⟨v, hv, eq⟩ := mem_map.mp h2
    have same := f.injective eq
    subst v
    exact disjoint_left.mp (dis hs ht (fun h => ne (by rw [h]))) hu hv
  · intro A ha x hx
    obtain ⟨S, _, rfl⟩ := mem_image.mp ha
    obtain ⟨u, _, rfl⟩ := mem_map.mp hx
    exact inside _
  · intro A ha
    obtain ⟨S, hs, rfl⟩ := mem_image.mp ha
    exact good S hs
  · rw [eq, card_map]
    exact card_biUnion dis

end

end TotalColoring.Extraction

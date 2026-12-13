import TotalColoring.Nonadjacent

/-! Supply the exterior constraint graph with the actual enlarged parts
from the two-scale extraction. Ordinary cores of the first family are
included without modification. -/

namespace TotalColoring.Extraction

open Finset
open scoped Classical

noncomputable section

variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {d K J : ℕ} {μ L w r ε : ℝ} {α σ : ℕ → ℝ} {A P : Finset (Finset V)}
    {parts : Finset V → Finset (Finset V)}

def NewPart (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (μ ε : ℝ)
    (A P : Finset (Finset V)) (parts : Finset V → Finset (Finset V))
    (W U : Finset V) : Prop :=
  ∃ S ∈ parts W, ∃ T ∈ parts W, S ∪ T = W ∧ U = bigger G d μ A P S T ∧
    TightBounds G d μ ε (exteriorSet G d μ A P parts) U (bigger G d μ A P T S)

def tightFamily (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (μ ε : ℝ)
    (A P : Finset (Finset V)) (parts : Finset V → Finset (Finset V)) :=
  A ∪ univ.filter (fun U => ∃ W ∈ P, NewPart G d μ ε A P parts W U)

namespace Extracted

variable (h : Extracted G d μ w L r ε σ α K J A P parts)
    {W S T U : Finset V}

include h

theorem bigger_inside (hw : W ∈ P) (hs : S ∈ parts W) (ht : T ∈ parts W) :
    bigger G d μ A P S T ⊆ enlarged G d μ A P parts W := by
  intro x hx
  rcases mem_union.mp hx with before | later
  · exact mem_union_left _ ((h.original W hw).inside _ hs before)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨T, ht, later⟩)

theorem part_inside (hw : W ∈ P) (hu : NewPart G d μ ε A P parts W U) :
    U ⊆ enlarged G d μ A P parts W := by
  obtain ⟨_, hs, _, ht, _, rfl, _⟩ := hu
  exact h.bigger_inside hw hs ht

theorem represents (hw : W ∈ P) (hs : S ∈ parts W) :
    ∃ U ∈ tightFamily G d μ ε A P parts, S ⊆ U ∧ NewPart G d μ ε A P parts W U := by
  obtain ⟨T, ht, eq, tight⟩ := h.tight W hw S hs
  have good : NewPart G d μ ε A P parts W (bigger G d μ A P S T) :=
    ⟨S, hs, T, ht, eq, rfl, tight⟩
  exact ⟨_, mem_union_right _ (mem_filter.mpr ⟨mem_univ _, W, hw, good⟩),
    subset_union_left, good⟩

theorem partner_unique (hd : 0 < d) (tiny : ε < 1) (hw : W ∈ P) (hs : S ∈ parts W)
    (ht : T ∈ parts W) (hu : U ∈ parts W) (one : S ∪ T = W) (two : S ∪ U = W) :
    T = U := by
  have orig := h.original W hw
  have force (Y : Finset V) (hy : Y ∈ parts W) (sub : Y ⊆ S) : Y = S := by
    by_contra ne
    have low := (orig.size Y hy).1
    have pos : 0 < (Y.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (by linarith only [tiny]) (by positivity)) low
    obtain ⟨x, hx⟩ := card_pos.mp (by exact_mod_cast pos : 0 < Y.card)
    exact disjoint_left.mp (show Disjoint Y S from orig.disjoint hy hs ne) hx (sub hx)
  by_contra ne
  have dis : Disjoint T U := orig.disjoint ht hu ne
  have subT : T ⊆ S := by
    intro x hx
    have xin := orig.inside T ht hx
    rw [← two] at xin
    exact (mem_union.mp xin).resolve_right (disjoint_left.mp dis hx)
  have subU : U ⊆ S := by
    intro x hx
    have xin := orig.inside U hu hx
    rw [← one] at xin
    exact (mem_union.mp xin).resolve_right (disjoint_right.mp dis hx)
  exact ne ((force T ht subT).trans (force U hu subU).symm)

theorem part_disjoint (hd : 0 < d) (tiny : ε < 1) (reg : G.IsRegularOfDegree d)
    (small : μ < 1) (hw : W ∈ P)
    (ht : NewPart G d μ ε A P parts W T) (hu : NewPart G d μ ε A P parts W U)
    (ne : T ≠ U) : Disjoint T U := by
  obtain ⟨B, hb, C, hc, eq, rfl, _⟩ := ht
  obtain ⟨D, hd', E, he, eq', rfl, _⟩ := hu
  have fst : B ≠ D := by
    intro same
    subst D
    exact ne (by rw [h.partner_unique hd tiny hw hb hc he eq eq'])
  have snd : C ≠ E := by
    intro same
    subst E
    exact fst (h.partner_unique hd tiny hw hc hb hd' ((union_comm _ _).trans eq)
      ((union_comm _ _).trans eq'))
  have orig := h.original W hw
  have sep : Disjoint B D := orig.disjoint hb hd' fst
  have sep' : Disjoint C E := orig.disjoint hc he snd
  have awayB := avoids_original (A := A) hw (orig.inside _ hb)
  have awayD := avoids_original (A := A) hw (orig.inside _ hd')
  unfold bigger
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  exact ⟨⟨sep, awayB.symm.mono_right (filter_subset _ _)⟩,
    awayD.mono_left (filter_subset _ _), unique_contact G reg hd small sep'⟩

theorem separate (hd : 0 < d) (tiny : ε < 1) (reg : G.IsRegularOfDegree d)
    (small : μ < 1) :
    (tightFamily G d μ ε A P parts : Set (Finset V)).PairwiseDisjoint id := by
  intro B hb D hd' ne
  change Disjoint B D
  rcases mem_union.mp hb with first | second <;> rcases mem_union.mp hd' with left | right
  · exact h.pack.first.disjoint first left ne
  · obtain ⟨W, hw, hu⟩ := (mem_filter.mp right).2
    exact (h.avoids W hw).symm.mono
      (fun x hx => mem_covered.mpr ⟨B, first, hx⟩) (h.part_inside hw hu)
  · obtain ⟨W, hw, hu⟩ := (mem_filter.mp second).2
    exact (h.avoids W hw).mono (h.part_inside hw hu)
      (fun x hx => mem_covered.mpr ⟨D, left, hx⟩)
  · obtain ⟨W, hw, hu⟩ := (mem_filter.mp second).2
    obtain ⟨Y, hy, hv⟩ := (mem_filter.mp right).2
    by_cases same : W = Y
    · subst Y
      exact h.part_disjoint hd tiny reg small hw hu hv ne
    exact (h.disjoint hw hy same).mono (h.part_inside hw hu) (h.part_inside hy hv)

theorem contacts (hd : 0 < d) (tiny : ε < 1) (reg : G.IsRegularOfDegree d)
    (small : μ < 1) (fine : 2 * ε ≤ 100 * w) :
    Contacts G d w (exteriorSet G d μ A P parts) (tightFamily G d μ ε A P parts) := by
  let X := exteriorSet G d μ A P parts
  have away (W : Finset V) (hw : W ∈ P) : Disjoint X (enlarged G d μ A P parts W) := by
    exact disjoint_left.mpr fun x hx hwx => (mem_sdiff.mp hx).2
      (mem_union_right _ (mem_biUnion.mpr ⟨W, hw, hwx⟩))
  have outside (Y : Finset V) (hy : Y ∈ tightFamily G d μ ε A P parts) : Disjoint X Y := by
    rcases mem_union.mp hy with first | second
    · exact disjoint_left.mpr fun x hx hyx => (mem_sdiff.mp hx).2
        (mem_union_left _ (mem_covered.mpr ⟨Y, first, hyx⟩))
    obtain ⟨W, hw, part⟩ := (mem_filter.mp second).2
    exact (away W hw).mono_right (h.part_inside hw part)
  refine ⟨reg, h.separate hd tiny reg small, outside, ?_, ?_⟩
  · intro Y hy
    have out := outside Y hy
    rcases mem_union.mp hy with first | second
    · exact (sum_contacts_le_boundary G reg out).trans (h.pack.first.core Y first).cut
    obtain ⟨W, hw, part⟩ := (mem_filter.mp second).2
    obtain ⟨B, hb, D, hd', _, rfl, tight⟩ := part
    have dis := (away W hw).mono_right (h.bigger_inside hw hd' hb)
    rw [sum_degreeTo_comm]
    refine le_trans ?_ (tight.boundary.trans (mul_le_mul_of_nonneg_right fine (sq_nonneg _)))
    exact sum_le_sum fun x _ => le_sub_iff_add_le.mpr (degreeTo_add_le G reg dis x)
  · intro Y sub cap
    rw [sum_degreeTo_self]
    exact h.firstGap Y sub cap

end Extracted

end

end TotalColoring.Extraction

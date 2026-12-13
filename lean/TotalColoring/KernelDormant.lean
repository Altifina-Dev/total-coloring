import TotalColoring.BalanceTests

/-! The walk on physical vertices has a complementary set of
unused vertices, all in auxiliary parts of paired blocks. -/

namespace TotalColoring.Host.Parts

open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) (d : ℕ)

def dormant : Finset (P.Vertex G L d) := univ.filter (P.aux G L d)

theorem mem_dormant (x : P.Vertex G L d) :
    x ∈ P.dormant G L d ↔ P.aux G L d x := by simp [dormant]

theorem live_active {x : P.Vertex G L d} (hx : x ∈ P.liveZone G L d) :
    x ∉ P.dormant G L d :=
  mt (P.mem_dormant G L d x).mp (P.aux_away G x ((P.mem_liveZone G L d x).mp hx))

omit [Fintype V] [Fintype I] in
theorem part_active {i : I} {x : P.Vertex G L d} (hx : x ∈ P.originalPart G L d i) :
    ¬P.aux G L d x := by
  obtain ⟨y, _, rfl⟩ := mem_map.mp hx
  exact id

theorem live_outside {x : P.Vertex G L d} (hx : x ∈ P.liveZone G L d)
    (i : I) (ne : P.opposite i ≠ i) : x ∉ P.originalPart G L d i :=
  fun hit => P.liveZone_outside G L d x hx _ (P.originalCore_mem G L d i ne)
    (mem_union_left _ hit)

theorem active_cases {x : P.Vertex G L d} (hx : ¬P.aux G L d x) :
    x ∈ P.liveZone G L d ∨ ∃ i, P.opposite i ≠ i ∧ x ∈ P.originalPart G L d i := by
  by_cases live : x ∈ P.liveZone G L d
  · exact .inl live
  rw [P.mem_liveZone] at live
  push Not at live
  obtain ⟨i, ne, hit⟩ := live
  obtain ⟨(v | p | b) | z, _, rfl⟩ := mem_map.mp hit
  · exact .inr ⟨i, ne, mem_map.mpr ⟨v.val,v.property,rfl⟩⟩
  · exact (hx ne).elim
  · exact (hx ne).elim
  · exact (hx ne).elim

theorem dormant_size (reg : G.IsRegularOfDegree d) (ready : Ready L d)
    (bounds : P.Bounds G d L) (ne : (P.dormant G L d).Nonempty) :
    d+1 ≤ (P.dormant G L d).card := by
  obtain ⟨x,hx⟩ := ne
  have paired : ∃ i, P.opposite i ≠ i := by
    have mem := (P.mem_dormant G L d x).mp hx
    rcases x with v | ⟨i,p⟩ | ⟨i,b⟩ | ⟨i,z⟩
    · exact False.elim mem
    · exact ⟨i,mem⟩
    · exact ⟨i,mem⟩
    · exact ⟨i,mem⟩
  obtain ⟨i,hi⟩ := paired
  have sub : P.shortSet G L d i ⊆ P.dormant G L d :=
    fun x h => (P.mem_dormant G L d x).mpr (P.aux_short G i hi x h)
  have size := (P.prescribed_data G ready reg bounds i).short_lower ready
    (P.short_size G ready bounds i)
  apply le_trans _ (card_le_card sub)
  rw [shortSet, card_map, card_map, card_univ]
  have gt : (d:ℝ) < Fintype.card (P.Short G L d i) := by
    linarith only [size, ready.degree, mul_le_mul_of_nonneg_right ready.scale (Nat.cast_nonneg d)]
  exact Nat.cast_lt.mp gt

end
end TotalColoring.Host.Parts

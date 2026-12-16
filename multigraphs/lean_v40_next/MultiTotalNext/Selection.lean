import MultiTotalNext.Piece

/-! Selecting the typed family and identifying the distinct parts.
An ordinary core contributes one index. In the bipartite case both
indices occur and the involution exchanges them. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E)

structure Selection (D n N J : ℕ) (α : ℕ → ℝ) (β γ : ℝ) (Y : Finset V) where
  cores : Finset (Finset V)
  best : Maximum (G.Competitor D n N J α) Y cores
  gaps : G.DensityGaps D N β γ Y cores

theorem select_cores {t n N : ℕ} (ht : 0 < t) (hn : 0 < n) (hN : 0 < N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (D : ℕ),
      0 < D → G.delta ≤ D → G.mu ≤ t → ∀ γ : ℝ, 10 < γ*n →
      ∀ Y : Finset V, Nonempty (G.Selection D n N J α β γ Y) := by
  obtain ⟨J,hJ,β,hb,bs,choose⟩ := lemma_6_2 ht hn hN α pos
  refine ⟨J,hJ,β,hb,bs,?_⟩
  intro V E _ _ G D dp bound mult γ gp Y
  obtain ⟨P,best⟩ := exists_maximum (G.Competitor D n N J α) Y
  exact ⟨⟨P,best,choose G D dp bound mult γ gp _ (fun _ x => x) Y P best⟩⟩

namespace Selection

variable {G} {D n N J : ℕ} {α : ℕ → ℝ} {β γ : ℝ} {Y : Finset V}
    (P : G.Selection D n N J α β γ Y)

def data (s : P.cores) := (P.best.1.valid _ s.property).piece

abbrev idx := {i : P.cores × Bool //
  i.2 = false ∨ (P.data i.1).side false ≠ (P.data i.1).side true}

def part (i : P.idx) := (P.data i.val.1).side i.val.2

def pair (i : P.idx) : P.idx :=
  if h : (P.data i.val.1).side false = (P.data i.val.1).side true
  then ⟨(i.val.1,false),Or.inl rfl⟩
  else ⟨(i.val.1,!i.val.2),Or.inr h⟩

theorem pair_core (i : P.idx) : (P.pair i).val.1 = i.val.1 := by
  unfold pair
  split <;> rfl

theorem pair_part (i : P.idx) : P.part (P.pair i) = (P.data i.val.1).side (!i.val.2) := by
  unfold pair
  split
  · next h =>
      have e := i.property.resolve_right (fun k => k h)
      rw [e]
      exact h
  · rfl

theorem invol : Function.Involutive P.pair := by
  have bit (i : P.idx) : (P.pair i).val.2 =
      if (P.data i.val.1).side false = (P.data i.val.1).side true then false else !i.val.2 := by
    unfold pair
    split <;> simp_all
  intro i
  apply Subtype.ext
  apply Prod.ext
  · rw [P.pair_core, P.pair_core]
  · rw [bit, P.pair_core, bit]
    split
    · next eq => exact (i.property.resolve_right (fun k => k eq)).symm
    · simp

theorem part_sub (i : P.idx) : P.part i ⊆ i.val.1.val := (P.data i.val.1).sub i.val.2

theorem inside (i : P.idx) : P.part i ⊆ Y :=
  (P.part_sub i).trans (P.best.1.inside _ i.val.1.property)

theorem sep (i j : P.idx) (h : i ≠ j) : Disjoint (P.part i) (P.part j) := by
  by_cases e : i.val.1 = j.val.1
  · obtain ⟨⟨s,b⟩,hb⟩ := i
    obtain ⟨⟨z,c⟩,hc⟩ := j
    change s = z at e
    subst z
    cases b <;> cases c
    · exact (h rfl).elim
    · exact (P.data s).shape.resolve_left (hc.resolve_left (by simp))
    · exact ((P.data s).shape.resolve_left (hb.resolve_left (by simp))).symm
    · exact (h rfl).elim
  · exact (P.best.1.disjoint i.val.1.property j.val.1.property
      (fun he => e (Subtype.ext he))).mono (P.part_sub i) (P.part_sub j)

theorem cover_iff (x : V) : x ∈ covered P.cores ↔ ∃ i : P.idx, x ∈ P.part i := by
  constructor
  · intro hx
    obtain ⟨S,hs,h⟩ := mem_covered.mp hx
    let s : P.cores := ⟨S,hs⟩
    change x ∈ s.val at h
    rw [← (P.data s).total] at h
    rcases mem_union.mp h with l | r
    · exact ⟨⟨(s,false),Or.inl rfl⟩,l⟩
    · by_cases eq : (P.data s).side false = (P.data s).side true
      · exact ⟨⟨(s,false),Or.inl rfl⟩,show x ∈ (P.data s).side false by rw [eq]; exact r⟩
      · exact ⟨⟨(s,true),Or.inr eq⟩,r⟩
  · rintro ⟨i,hi⟩
    exact mem_covered.mpr ⟨_,i.val.1.property,P.part_sub i hi⟩

end Selection

end
end MultiTotal.Graph

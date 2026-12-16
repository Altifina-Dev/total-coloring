import MultiTotalNext.DenseProjection
import TotalColoring.ExtractionPacking

/-! Forget the order of the two shores when counting covered vertices.
Adapted from V64CoresOfPartition in Overfull,
commit 318aa42fafb03caed4bfacd8c680791283c40fe3. -/

namespace Overfull.V64.WidePartition

open Overfull.V64.WeightedPartition TotalColoring.Extraction
open Finset Overfull.Partition Overfull.DoubleCover Overfull.V64.WeightedRefinement
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Multigraph V E}

private abbrev ex : (V × Bool) ↪ (V × Bool) := exchange.toEmbedding

private theorem mem_side (W : Finset (V × Bool)) (b : Bool) (v : V) :
    v ∈ baseSide W b ↔ (v,b) ∈ W := by
  simp [baseSide]

omit [Fintype V] [DecidableEq V] in
private theorem mem_ex (W : Finset (V × Bool)) (v : V) (b : Bool) :
    (v,b) ∈ W.map ex ↔ (v,!b) ∈ W := by
  constructor
  · intro h
    obtain ⟨⟨u,c⟩,hy,eq⟩ := mem_map.mp h
    have e1 : u = v := congrArg Prod.fst eq
    have e2 : (!c) = b := congrArg Prod.snd eq
    subst e1
    subst e2
    simpa using hy
  · intro h
    refine mem_map.mpr ⟨(v,!b),h,?_⟩
    change ((v,!!b) : V × Bool) = (v,b)
    rw [Bool.not_not]

private theorem side_ex (W : Finset (V × Bool)) (b : Bool) :
    baseSide (W.map ex) b = baseSide W (!b) := by
  ext v
  rw [mem_side,mem_side,mem_ex]

def footprint (W : Finset (V × Bool)) : Finset V := baseSide W false ∪ baseSide W true

theorem WideCorePartition.pack {r Δ : ℕ} {hr : 0 < r} {cap : G.MultiplicityLE r}
    {s : WalkScale} {ξ : ℝ} (P : WideCorePartition G (Δ := Δ) hr cap s ξ)
    {X : Type} {Y : Finset X} (f : V ↪ X) (inside : ∀ x, f x ∈ Y)
    {admit : Finset X → Prop} (good : ∀ W ∈ P.parts, admit ((footprint W).map f)) :
    ∃ Q, Packing admit Y Q ∧ Fintype.card V ≤ (covered Q).card + P.exceptional.card := by
  have notExc (W : Finset (V × Bool)) (hW : W ∈ P.parts) (v : V) (hv : v ∈ baseSide W false) :
      v ∉ P.exceptional := fun h => P.outside v h W hW hv
  have unique (W₁ W₂ : Finset (V × Bool)) (h₁ : W₁ ∈ P.parts) (h₂ : W₂ ∈ P.parts) (v : V)
      (v₁ : v ∈ baseSide W₁ false) (v₂ : v ∈ baseSide W₂ false) : W₁ = W₂ := by
    obtain ⟨W,_,uniq⟩ := (P.covers v).mp (notExc W₁ h₁ v v₁)
    exact (uniq W₁ ⟨h₁,v₁⟩).trans (uniq W₂ ⟨h₂,v₂⟩).symm
  let key : Finset (V × Bool) → Finset V := footprint
  have key_ex (W : Finset (V × Bool)) : key (W.map ex) = key W := by
    change baseSide (W.map ex) false ∪ baseSide (W.map ex) true = _
    rw [side_ex,side_ex]
    exact union_comm _ _
  have rep (W : Finset (V × Bool)) (hw : W ∈ P.parts) (x : V) (hx : x ∈ key W) :
      ∃ T ∈ P.parts, x ∈ baseSide T false ∧ key T = key W := by
    rcases mem_union.mp hx with h|h
    · exact ⟨W,hw,h,rfl⟩
    · exact ⟨W.map ex,P.exchange_closed W hw,by rw [side_ex]; exact h,key_ex W⟩
  let R := P.parts.image key
  have dis : (R : Set (Finset V)).PairwiseDisjoint id := by
    intro A ha B hb ne
    obtain ⟨W,hw,rfl⟩ := mem_image.mp ha
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hb
    refine disjoint_left.mpr fun x hx hy => ne ?_
    obtain ⟨W',hw',h₁,e₁⟩ := rep W hw x hx
    obtain ⟨Z',hz',h₂,e₂⟩ := rep Z hz x hy
    exact e₁.symm.trans ((congrArg key (unique W' Z' hw' hz' x h₁ h₂)).trans e₂)
  have incl : (univ : Finset V) ⊆ covered R ∪ P.exceptional := by
    intro x _
    by_cases h : x ∈ P.exceptional
    · exact mem_union_right _ h
    obtain ⟨W,⟨hw,hx⟩,_⟩ := (P.covers x).mp h
    exact mem_union_left _ (mem_covered.mpr ⟨key W,mem_image_of_mem key hw,mem_union_left _ hx⟩)
  obtain ⟨Q,hQ,hc⟩ := packing_map (admit := admit) f R dis inside (by
    intro S h
    obtain ⟨W,hw,rfl⟩ := mem_image.mp h
    exact good W hw)
  refine ⟨Q,hQ,?_⟩
  have tmp : Packing (fun _ => True) univ R := ⟨dis,fun _ _ => subset_univ _,fun _ _ => trivial⟩
  have size := tmp.volume
  rw [hc, ← size, ← card_univ]
  exact (card_le_card incl).trans (card_union_le _ _)

end Overfull.V64.WidePartition

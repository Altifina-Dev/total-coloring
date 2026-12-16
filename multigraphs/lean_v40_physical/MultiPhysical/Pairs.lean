import MultiGrouped.Block
import MultiGrouped.Actual
import MultiDivision.Blocks

/-! Pair the representative shores of grouped bipartite cores and
the original shores of ungrouped bipartite cores. The projection is
injective on the ungrouped vertices, whose images are disjoint from
every representative. -/

namespace MultiTotal.Physical

open Finset Graph TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ : ℝ} {C : Grouping P J}

omit [Fintype E] in
theorem part_off {U : Type} (i : ↥C.K) {x : V} (hx : x ∈ P.part i.val) :
    ¬ C.inside (.inl x : V ⊕ U) := by
  rintro ⟨j,y,hy,eq⟩
  obtain ⟨k,off,mem⟩ := C.index hy
  exact off ((P.unique (Sum.inl.inj eq ▸ hx) mem) ▸ i.property)

variable (B : Packing C G μ d θ) (U : Type) [DecidableEq (B.Point U)]

def original (i : I) := (P.part i).image fun x => B.project (.inl x : V ⊕ U)

theorem mem_original (i : ↥C.K) (x : V ⊕ U) :
    B.project x ∈ original B U i.val ↔ ∃ y ∈ P.part i.val, x = .inl y := by
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := mem_image.mp hx
    exact ⟨y,hy,B.isolated (part_off i hy) _ eq.symm⟩
  · rintro ⟨y,hy,rfl⟩
    exact mem_image.mpr ⟨y,hy,rfl⟩

theorem original_card (i : ↥C.K) : (original B U i.val).card = (P.part i.val).card := by
  apply card_image_of_injOn
  intro x _ y hy eq
  exact Sum.inl.inj (B.isolated (part_off i hy) _ eq)

theorem original_disjoint (i j : ↥C.K) (ne : i ≠ j) :
    Disjoint (original B U i.val) (original B U j.val) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨y,mem,rfl⟩ := mem_image.mp hx
  obtain ⟨z,hz,eq⟩ := (mem_original B U j _).mp hy
  exact ne (Subtype.ext (P.unique (Sum.inl.inj eq ▸ mem) hz))

theorem original_ix (i : ↥C.K) {x : B.Point U} (hx : x ∈ original B U i.val) :
    B.ix x = none := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [B.outside (part_off i hy)]
  rfl

structure Pairs (D : PairedParts (B.Point U)) : Prop where
  grouped : ∀ i, P.opposite (C.head i) ≠ C.head i → ∀ b,
    B.shore U i b ∈ D.parts ∧ D.mate (B.shore U i b) = B.shore U i (!b)
  ungrouped : ∀ i : ↥C.K, P.opposite i.val ≠ i.val →
    original B U i.val ∈ D.parts ∧
    D.mate (original B U i.val) = original B U (P.opposite i.val)
  outside : ∀ x : V ⊕ U, ¬ C.inside x →
    (∀ i : ↥C.K, P.opposite i.val ≠ i.val → ∀ y ∈ P.part i.val, x ≠ .inl y) →
    ∀ T ∈ D.blocks, B.project x ∉ T

omit [DecidableEq (B.Point U)] in
theorem shore_nonempty (ne : ∀ i, (P.part i).Nonempty)
    (j : J) (pair : P.opposite (C.head j) ≠ C.head j) (b : Bool) :
    (B.shore U j b).Nonempty := by
  rw [← card_pos,B.card_shore]
  cases b
  · obtain ⟨x,hx⟩ := ne (P.opposite (C.head j))
    have hr : x ∈ C.R j := by rwa [Grouping.R,ite_eq_right pair]
    obtain ⟨v,_⟩ := (B.label j).right x hr
    exact Nat.zero_lt_of_lt v.isLt
  · obtain ⟨x,hx⟩ := ne (C.head j)
    obtain ⟨v,_⟩ := (B.label j).left x hx
    exact Nat.zero_lt_of_lt v.isLt

theorem pairs [Fintype J] (ne : ∀ i, (P.part i).Nonempty) :
    ∃ D : PairedParts (B.Point U), Pairs B U D := by
  let L := {i : J // P.opposite (C.head i) ≠ C.head i} × Bool
  let R := {i : ↥C.K // P.opposite i.val ≠ i.val}
  let next (i : R) : R :=
    ⟨⟨P.opposite i.val.val,C.opp _ i.val.property⟩,
      fun eq => i.property (P.inv.injective eq)⟩
  let S : L ⊕ R → Finset (B.Point U) := Sum.elim
    (fun p => B.shore U p.1.val p.2) (fun i => original B U i.val.val)
  let opp : L ⊕ R → L ⊕ R := Sum.elim
    (fun p => .inl (p.1,!p.2)) (fun i => .inr (next i))
  have inv : Function.Involutive opp := by
    rintro (⟨i,b⟩ | j)
    · cases b <;> rfl
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext (P.inv j.val.val)))
  have cross (p : L) (i : R) : Disjoint (S (.inl p)) (S (.inr i)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have a := ((B.mem_shore p.1.val p.2 x).mp hx).1
    rw [original_ix B U i.val hy] at a
    contradiction
  have dis : Pairwise fun i j => Disjoint (S i) (S j) := by
    rintro (p | i) (q | j) diff
    · refine disjoint_left.mpr fun x hx hy => diff (congrArg Sum.inl ?_)
      obtain ⟨ix,side⟩ := (B.mem_shore p.1.val p.2 x).mp hx
      obtain ⟨ix',side'⟩ := (B.mem_shore q.1.val q.2 x).mp hy
      exact Prod.ext (Subtype.ext (Option.some.inj (ix.symm.trans ix'))) (side.symm.trans side')
    · exact cross p j
    · exact (cross q i).symm
    · exact original_disjoint B U i.val j.val fun eq => diff (congrArg Sum.inr (Subtype.ext eq))
  have pos : ∀ i, (S i).Nonempty := by
    rintro (p | i)
    · exact shore_nonempty B U ne _ p.1.property p.2
    · exact (ne i.val.val).image _
  obtain ⟨D,mem,mate,out⟩ := PairedParts.realize S opp inv dis pos
  refine ⟨D,fun i hi b => ⟨mem (.inl (⟨i,hi⟩,b)),mate (.inl (⟨i,hi⟩,b))⟩,
    fun i hi => ⟨mem (.inr ⟨i,hi⟩),mate (.inr ⟨i,hi⟩)⟩,?_⟩
  intro x off away
  apply out
  rintro (p | i) hit
  · have eq := ((B.mem_shore p.1.val p.2 _).mp hit).1
    rw [B.outside off] at eq
    cases eq
  · obtain ⟨y,hy,eq⟩ := (mem_original B U i.val x).mp hit
    exact away i.val i.property y hy eq

namespace Pairs

variable {B U} {D : PairedParts (B.Point U)} (h : Pairs B U D)

include h

theorem auxiliary (x : U) : ∀ T ∈ D.blocks, B.project (.inr x) ∉ T := by
  apply h.outside
  · rintro ⟨_,_,_,eq⟩
    contradiction
  · exact fun _ _ _ _ => Sum.inr_ne_inl

theorem exterior (x : V) (hx : P.exterior x) : ∀ T ∈ D.blocks, B.project (.inl x) ∉ T := by
  apply h.outside
  · rintro ⟨j,y,hy,eq⟩
    obtain ⟨i,_,mem⟩ := C.index hy
    exact hx i ((Sum.inl.inj eq).symm ▸ mem)
  · exact fun i _ _ hy eq => hx i.val ((Sum.inl.inj eq).symm ▸ hy)

theorem ordinary (i : ↥C.K) (fixed : P.opposite i.val = i.val)
    (x : V) (hx : x ∈ P.part i.val) : ∀ T ∈ D.blocks, B.project (.inl x) ∉ T := by
  refine h.outside _ (part_off i hx) ?_
  intro j pair y hy eq
  have same := P.unique (Sum.inl.inj eq ▸ hx) hy
  exact pair (same ▸ fixed)

end Pairs
end
end MultiTotal.Physical

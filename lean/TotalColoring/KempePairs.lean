import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Disjoint

/-! Pair opposite ends within disjoint finite parts. Each part uses
an embedding of its smaller class of pure ends into its larger class.
Vertices belonging to both classes or neither remain unpaired. -/

namespace TotalColoring.Kempe

open Finset
open scoped Classical
noncomputable section

variable {V : Type*}

structure Pairing (parts : Finset (Finset V)) (P Q : V → Prop) where
  R : V → V → Prop
  symm : ∀ {x y}, R x y → R y x
  unique : ∀ {x y z}, R x y → R x z → y = z
  inside : ∀ {x y}, R x y → ∃ S ∈ parts, x ∈ S ∧ y ∈ S
  opposite : ∀ {x y}, R x y → ((P x ∧ ¬Q x) ∧ (Q y ∧ ¬P y)) ∨
    ((Q x ∧ ¬P x) ∧ (P y ∧ ¬Q y))
  full : ∀ S ∈ parts, (∀ x ∈ S, P x → ¬Q x → ∃ y, R x y) ∨
    (∀ x ∈ S, Q x → ¬P x → ∃ y, R x y)

namespace Pairing

variable {parts : Finset (Finset V)} {P Q : V → Prop} (F : Pairing parts P Q)

def swap : Pairing parts Q P where
  R := F.R
  symm := F.symm
  unique := F.unique
  inside := F.inside
  opposite h := (F.opposite h).symm
  full S h := (F.full S h).symm

theorem partner_mem (sep : ∀ S ∈ parts, ∀ T ∈ parts, S ≠ T → Disjoint S T)
    {S : Finset V} (hs : S ∈ parts) {x y : V} (hx : x ∈ S) (h : F.R x y) : y ∈ S := by
  obtain ⟨T, ht, tx, ty⟩ := F.inside h
  have eq : S = T := by_contra fun ne => disjoint_left.mp (sep S hs T ht ne) hx tx
  exact eq.symm ▸ ty

end Pairing

private theorem pair_small (S : Finset V) (P Q : V → Prop)
    (size : (S.filter fun x => P x ∧ ¬Q x).card ≤ (S.filter fun x => Q x ∧ ¬P x).card) :
    Nonempty (Pairing {S} P Q) := by
  let L := S.filter fun x => P x ∧ ¬Q x
  let U := S.filter fun x => Q x ∧ ¬P x
  obtain ⟨e⟩ : Nonempty (↥L ↪ ↥U) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_coe]; exact size)
  have left (i : L) : i.val ∈ S ∧ P i.val ∧ ¬Q i.val := mem_filter.mp i.property
  have right (i : L) : (e i).val ∈ S ∧ Q (e i).val ∧ ¬P (e i).val := mem_filter.mp (e i).property
  let link (x y : V) := ∃ i : L, x = i.val ∧ y = (e i).val
  refine ⟨⟨fun x y => link x y ∨ link y x, fun h => h.symm, ?_, ?_, ?_, ?_⟩⟩
  · intro x y z xy xz
    rcases xy with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · rcases xz with ⟨j, h, rfl⟩ | ⟨j, rfl, h⟩
      · rw [show i = j from Subtype.ext h]
      · exact ((right j).2.2 (h ▸ (left i).2.1)).elim
    · rcases xz with ⟨j, h, rfl⟩ | ⟨j, rfl, h⟩
      · exact ((right i).2.2 (h.symm ▸ (left j).2.1)).elim
      · rw [e.injective (Subtype.ext h)]
  · rintro x y (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · exact ⟨S, mem_singleton_self _, (left i).1, (right i).1⟩
    · exact ⟨S, mem_singleton_self _, (right i).1, (left i).1⟩
  · rintro x y (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · exact Or.inl ⟨(left i).2, (right i).2⟩
    · exact Or.inr ⟨(right i).2, (left i).2⟩
  · intro T ht
    obtain rfl := mem_singleton.mp ht
    refine Or.inl ?_
    intro x hx px qx
    let i : L := ⟨x, mem_filter.mpr ⟨hx, px, qx⟩⟩
    exact ⟨(e i).val, Or.inl ⟨i, rfl, rfl⟩⟩

theorem exists_pairing (parts : Finset (Finset V))
    (sep : ∀ S ∈ parts, ∀ T ∈ parts, S ≠ T → Disjoint S T) (P Q : V → Prop) :
    Nonempty (Pairing parts P Q) := by
  have one (S : Finset V) : Nonempty (Pairing {S} P Q) := by
    rcases le_total (S.filter fun x => P x ∧ ¬Q x).card (S.filter fun x => Q x ∧ ¬P x).card
      with le | ge
    · exact pair_small S P Q le
    · exact (pair_small S Q P ge).map Pairing.swap
  let F (S : Finset V) := Classical.choice (one S)
  have within {S : Finset V} {x y : V} (h : (F S).R x y) : x ∈ S ∧ y ∈ S := by
    obtain ⟨T, ht, pair⟩ := (F S).inside h
    exact mem_singleton.mp ht ▸ pair
  refine ⟨⟨fun x y => ∃ S ∈ parts, (F S).R x y, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro x y ⟨S, hs, h⟩
    exact ⟨S, hs, (F S).symm h⟩
  · rintro x y z ⟨S, hs, h⟩ ⟨T, ht, g⟩
    have eq : S = T := by_contra fun ne =>
      disjoint_left.mp (sep S hs T ht ne) (within h).1 (within g).1
    subst T
    exact (F S).unique h g
  · rintro x y ⟨S, hs, h⟩
    exact ⟨S, hs, within h⟩
  · rintro x y ⟨S, _, h⟩
    exact (F S).opposite h
  · intro S hs
    rcases (F S).full S (mem_singleton_self _) with left | right
    · refine Or.inl ?_
      intro x hx px qx
      obtain ⟨y, h⟩ := left x hx px qx
      exact ⟨y, S, hs, h⟩
    · refine Or.inr ?_
      intro x hx qx px
      obtain ⟨y, h⟩ := right x hx qx px
      exact ⟨y, S, hs, h⟩

end
end TotalColoring.Kempe

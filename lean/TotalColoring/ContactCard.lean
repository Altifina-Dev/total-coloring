import TotalColoring.ContactCombined
import TotalColoring.SelectionLocalSupport

/-! Incidence bounds for the contact masks and small-contact tests.
From either end of a path we count the parts with nonzero weight there.
A test reading the path must also have the path's own colour. -/

namespace TotalColoring.Selection.ContactData

open Finset
open scoped Classical
noncomputable section

private theorem union_card {X Y : Type} [DecidableEq Y] {s : Finset X} {f : X → Finset Y}
    {a b : ℕ} (size : s.card ≤ a) (rows : ∀ i, (f i).card ≤ b) :
    (s.biUnion f).card ≤ a * b := by
  refine card_biUnion_le.trans (le_trans ?_ (Nat.mul_le_mul_right b size))
  simpa only [sum_const, smul_eq_mul] using sum_le_sum (s := s) (fun i _ => rows i)

variable {P V C S : Type} {M M' L : ℕ} (D : ContactData P V C S)

private def touched [Fintype S] (p : P) :=
  (D.ends p).biUnion fun v => univ.filter fun s => D.weight s v ≠ 0

private theorem touched_card [Fintype S]
    (vertices : ∀ v, (univ.filter fun s => D.weight s v ≠ 0).card ≤ M') (p : P) :
    (D.touched p).card ≤ 2 * M' :=
  union_card (D.pair p) vertices

private def throughPart [Fintype V] [DecidableEq V] [DecidableEq P] (U : Finset P) (s : S) :=
  (univ.filter fun v => D.weight s v ≠ 0).biUnion fun v => U.filter fun p => v ∈ D.ends p

private theorem throughPart_card [Fintype V] [DecidableEq V] [DecidableEq P] (U : Finset P)
    (parts : ∀ s, (univ.filter fun v => D.weight s v ≠ 0).card ≤ M)
    (inc : ∀ v, (U.filter fun p => v ∈ D.ends p).card ≤ L) (s : S) :
    (D.throughPart U s).card ≤ M * L :=
  union_card (parts s) inc

variable [Fintype P] [DecidableEq P]

theorem mask_card [Fintype V] [DecidableEq V] [Fintype S] (U : Finset P) (ht : 0 ≤ D.t)
    (parts : ∀ s, (univ.filter fun v => D.weight s v ≠ 0).card ≤ M)
    (vertices : ∀ v, (univ.filter fun s => D.weight s v ≠ 0).card ≤ M')
    (inc : ∀ v, (U.filter fun p => v ∈ D.ends p).card ≤ L) (p : P) :
    (D.mask p ∩ U).card ≤ 2 * M' * M * L := by
  have sub : D.mask p ∩ U ⊆ (D.touched p).biUnion (D.throughPart U) := by
    intro q hq
    obtain ⟨hm, ha⟩ := mem_inter.mp hq
    obtain ⟨_, s, ⟨v, hv, h⟩, u, hu, k⟩ := D.mem_mask.mp hm
    refine mem_biUnion.mpr ⟨s, mem_biUnion.mpr ⟨v, hv, mem_filter.mpr
      ⟨mem_univ _, (ht.trans_lt h.1).ne'⟩⟩, ?_⟩
    exact mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, (ht.trans_lt k.1).ne'⟩,
      mem_filter.mpr ⟨ha, hu⟩⟩
  rw [mul_assoc (2 * M')]
  exact (card_le_card sub).trans
    (union_card (D.touched_card vertices p) (D.throughPart_card U parts inc))

variable [DecidableEq C]

omit [DecidableEq P] in
private theorem tests_hit {p : P} {i : C × S} (h : p ∈ D.tests i) :
    D.col p = i.1 ∧ ∃ v ∈ D.ends p, D.weight i.2 v ≠ 0 := by
  have nz : D.charge i.1 i.2 D.t p ≠ 0 := (mem_filter.mp h).2
  unfold charge at nz
  by_cases hc : D.col p = i.1
  · refine ⟨hc, ?_⟩
    by_contra! zero
    apply nz
    rw [ite_eq_left hc]
    exact sum_eq_zero fun v hv => by simp [zero v hv]
  · exact (nz (ite_eq_right hc)).elim

theorem tests_card [Fintype V] [DecidableEq V] (U : Finset P)
    (parts : ∀ s, (univ.filter fun v => D.weight s v ≠ 0).card ≤ M)
    (inc : ∀ v, (U.filter fun p => v ∈ D.ends p).card ≤ L) (i : C × S) :
    (D.tests i ∩ U).card ≤ M * L := by
  refine le_trans (card_le_card ?_) (D.throughPart_card U parts inc i.2)
  intro p hp
  obtain ⟨ht, ha⟩ := mem_inter.mp hp
  obtain ⟨_, v, hv, nz⟩ := D.tests_hit ht
  exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, nz⟩, mem_filter.mpr ⟨ha, hv⟩⟩

theorem tests_readers [Fintype C] [Fintype S]
    (vertices : ∀ v, (univ.filter fun s => D.weight s v ≠ 0).card ≤ M') (p : P) :
    (readers univ D.tests p).card ≤ 2 * M' := by
  have sub : readers univ D.tests p ⊆ (D.touched p).image (Prod.mk (D.col p)) := by
    intro i hi
    obtain ⟨hc, v, hv, nz⟩ := D.tests_hit (mem_filter.mp hi).2
    exact mem_image.mpr ⟨i.2, mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_univ _, nz⟩⟩,
      by rw [hc]⟩
  exact (card_le_card sub).trans (card_image_le.trans (D.touched_card vertices p))

end
end TotalColoring.Selection.ContactData

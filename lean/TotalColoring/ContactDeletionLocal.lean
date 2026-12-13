import TotalColoring.ContactDeletion
import TotalColoring.SelectionLocalScore

/-!
# Simultaneous deletion tests

The contact test reads the original selections. Intersecting its
survivors with a second rule therefore uses the union of the two sets
of inspected paths. It also preserves the light-load estimate.
-/

namespace TotalColoring.Selection.ContactData

open Finset
noncomputable section

variable {P V C S Ω Z : Type} [Fintype P] (D : ContactData P V C S)

theorem light_of_subset [DecidableEq C] (H K : P → Ω → Prop) (c : C) (s : S) (x : Ω)
    (small : D.load K c s D.t x ≤ D.ν / 2) (sub : ∀ p, H p x → D.keep K p x) :
    D.load H c s D.θ x ≤ D.ν :=
  (D.load_mono H c s D.θ x sub).trans (D.light K c s x small)

variable [DecidableEq P]

def jointMask (baseMask : P → Finset P) (p : P) :=
  baseMask p ∪ insert p (D.mask p)

theorem jointMask_symm (baseMask : P → Finset P)
    (symm : ∀ p q, q ∈ baseMask p → p ∈ baseMask q)
    (p q : P) (h : q ∈ D.jointMask baseMask p) : p ∈ D.jointMask baseMask q := by
  simp only [jointMask, mem_union, mem_insert] at h ⊢
  exact h.imp (symm p q) (Or.imp Eq.symm (D.mask_symm p q))

theorem jointMask_iff (baseMask : P → Finset P)
    (symm : ∀ p q, q ∈ baseMask p → p ∈ baseMask q) (p q : P) :
    q ∈ D.jointMask baseMask p ↔ p ∈ D.jointMask baseMask q :=
  ⟨D.jointMask_symm baseMask symm p q, D.jointMask_symm baseMask symm q p⟩

theorem jointMask_of_self (baseMask : P → Finset P) (p : P) (self : p ∈ baseMask p) :
    D.jointMask baseMask p = baseMask p ∪ D.mask p := by
  ext q
  simp only [jointMask, mem_union, mem_insert]
  constructor
  · rintro (h | rfl | h)
    · exact .inl h
    · exact .inl self
    · exact .inr h
  · exact Or.imp_right Or.inr

theorem jointMask_charge (baseMask : P → Finset P) (p : P) (self : p ∈ baseMask p)
    (f : P → ℝ) (nn : ∀ q, 0 ≤ f q) :
    ∑ q ∈ D.jointMask baseMask p, f q ≤ (∑ q ∈ baseMask p, f q) + ∑ q ∈ D.mask p, f q := by
  rw [D.jointMask_of_self baseMask p self, ← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun q _ => nn q)

theorem jointMask_card (baseMask : P → Finset P) (p : P) (self : p ∈ baseMask p)
    (U : Finset P) :
    (D.jointMask baseMask p ∩ U).card ≤ (baseMask p ∩ U).card + (D.mask p ∩ U).card := by
  rw [D.jointMask_of_self baseMask p self, union_inter_distrib_right]
  exact card_union_le _ _

variable [DecidableEq C] [Fintype C] [DecidableEq Z] {R : ℕ}
  (W : VacancyData P Z C R) (K : P → Run P R → Prop)

def joint (p : P) (x : Run P R) :=
  K p x ∧ D.keep (fun q y => W.schedule.selected R y q) p x

theorem joint_retained : W.Retained (D.joint W K) :=
  fun _ _ h => h.2.1

theorem joint_final (baseMask : P → Finset P) (rule : W.FinalRule K baseMask) :
    W.FinalRule (D.joint W K) (D.jointMask baseMask) := by
  intro p x y agree
  refine and_congr (rule p x y (fun q hq => agree q (mem_union_left _ hq))) ?_
  exact D.local_keep (fun q z => W.schedule.selected R z q) p x y
    (agree p (mem_union_right _ (mem_insert_self _ _)))
    (fun q hq => agree q (mem_union_right _ (mem_insert_of_mem hq)))

theorem joint_light (c : C) (s : S) (x : Run P R)
    (small : D.load (fun p y => W.schedule.selected R y p) c s D.t x ≤ D.ν / 2) :
    D.load (D.joint W K) c s D.θ x ≤ D.ν :=
  D.light_of_subset (D.joint W K) _ c s x small (fun _ h => h.2)

end
end TotalColoring.Selection.ContactData

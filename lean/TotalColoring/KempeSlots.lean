import TotalColoring.KempePermute

/-! Give each waiting vertex two labeled slots for its free colors.
Local permutations transport both slots along a recoloring. The count
of free colors depends only on the degree and the palette size. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V C W : Type} {G : SimpleGraph V}

structure Slots (A : Classes G C) (e : W → V) where
  color : W × Fin 2 → C
  inj : ∀ x, Function.Injective (fun i => color (x, i))
  exact_free : ∀ x c, A.free c (e x) ↔ ∃ i, color (x, i) = c

theorem exists_slots [Fintype C] (A : Classes G C) (e : W → V)
    (two : ∀ x, (univ.filter fun c => A.free c (e x)).card = 2) :
    Nonempty (Slots A e) := by
  let F (x : W) := univ.filter fun c => A.free c (e x)
  let pick (x : W) : Fin 2 ≃ ↥(F x) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe]; exact (two x).symm)
  refine ⟨⟨fun p => (pick p.1 p.2).val, fun x => Subtype.val_injective.comp (pick x).injective,
    ?_⟩⟩
  intro x c
  constructor
  · intro hc
    let a : ↥(F x) := ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
    exact ⟨(pick x).symm a, congrArg Subtype.val ((pick x).apply_symm_apply a)⟩
  · rintro ⟨i, rfl⟩
    exact (mem_filter.mp (pick x i).property).2

theorem two_of_cover [Fintype V] [Fintype C] (A B : Classes G C) (e : W → V)
    (coverA : A.covers) (coverB : B.covers)
    (two : ∀ x, (univ.filter fun c => A.free c (e x)).card = 2) :
    ∀ x, (univ.filter fun c => B.free c (e x)).card = 2 := by
  intro x
  have eq := (B.free_card_of_cover coverB (e x)).trans (A.free_card_of_cover coverA (e x)).symm
  exact (Nat.add_left_cancel eq).trans (two x)

variable {A : Classes G C} {e : W → V} (s : Slots A e) (f : V → Equiv.Perm C)
    (h : Consistent A f)

def Slots.move : Slots (recolor A f h) e where
  color x := f (e x.1) (s.color x)
  inj x := (f (e x)).injective.comp (s.inj x)
  exact_free x c := by
    change A.free ((f (e x)).symm c) (e x) ↔ _
    rw [s.exact_free]
    exact exists_congr fun _ => (f (e x)).eq_symm_apply

theorem Slots.move_color (x : W × Fin 2) :
    (s.move f h).color x = f (e x.1) (s.color x) := rfl

end
end TotalColoring.Kempe

import MultiTotal.Balance
import TotalColoring.KempePermute

/-!
Each permutation is local to a vertex. Agreement on every colored line
gives one new color per edge name, including when a pair has parallel
edges. The two missing colors of a waiting vertex move by that same
permutation. The slot construction follows v66 KempeSlots.
-/

namespace MultiTotal.Bits

open Finset
open scoped Classical
noncomputable section

variable {V E C W : Type} {G : Graph V E}

section Action

variable (A : G.Painting C) (f : V → Equiv.Perm C)

def Consistent := ∀ {x y c}, A.line c x y → f x c = f y c

variable (h : Consistent A f)

include h in
theorem at_endpoint {x : V} {e : E} (inc : G.Inc x e) :
    f (G.a e) (A.color e) = f x (A.color e) := by
  rcases inc with rfl | rfl
  · rfl
  · exact h ⟨e,rfl,.inl rfl,.inr rfl,G.ne e⟩

def recolor (h : Consistent A f) : G.Painting C where
  color e := f (G.a e) (A.color e)
  proper {x e g} he hg eq := by
    rw [at_endpoint A f h he,at_endpoint A f h hg] at eq
    exact A.proper he hg ((f x).injective eq)

theorem recolor_color (e : E) :
    (recolor A f h).color e = f (G.a e) (A.color e) := rfl

theorem recolor_hit (c : C) (x : V) :
    (recolor A f h).hit c x ↔ A.hit ((f x).symm c) x := by
  apply exists_congr
  intro e
  apply and_congr_right
  intro he
  rw [recolor_color,at_endpoint A f h he,Equiv.eq_symm_apply]

theorem recolor_free (c : C) (x : V) :
    ¬ (recolor A f h).hit (f x c) x ↔ ¬ A.hit c x := by
  rw [recolor_hit,Equiv.symm_apply_apply]

end Action

theorem missing [Fintype E] [Fintype C] (A : G.Painting C) (x : V) :
    G.deg x + (univ.filter fun c => ¬ A.hit c x).card = Fintype.card C := by
  have count : G.deg x = (univ.filter fun c => A.hit c x).card := by
    unfold Graph.deg
    apply card_bij (fun e _ => A.color e)
    · exact fun e he => mem_filter.mpr ⟨mem_univ _,e,(G.mem_star.mp he).2,rfl⟩
    · exact fun _ he _ hg => A.proper (G.mem_star.mp he).2 (G.mem_star.mp hg).2
    · intro c hc
      obtain ⟨e,he,eq⟩ := (mem_filter.mp hc).2
      exact ⟨e,G.mem_star.mpr ⟨mem_univ _,he⟩,eq⟩
  rw [count,card_filter_add_card_filter_not,card_univ]

structure Slots (A : G.Painting C) (e : W → V) where
  color : W × Fin 2 → C
  inj : ∀ x, Function.Injective (fun i => color (x,i))
  exact_free : ∀ x c, ¬ A.hit c (e x) ↔ ∃ i, color (x,i) = c

theorem exists_slots [Fintype C] (A : G.Painting C) (e : W → V)
    (two : ∀ x, (univ.filter fun c => ¬ A.hit c (e x)).card = 2) :
    Nonempty (Slots A e) := by
  let F (x : W) := univ.filter fun c => ¬ A.hit c (e x)
  let pick (x : W) : Fin 2 ≃ ↥(F x) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe]; exact (two x).symm)
  refine ⟨⟨fun p => (pick p.1 p.2).val,fun x => Subtype.val_injective.comp (pick x).injective,
    ?_⟩⟩
  intro x c
  constructor
  · intro hc
    let a : ↥(F x) := ⟨c,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
    exact ⟨(pick x).symm a,congrArg Subtype.val ((pick x).apply_symm_apply a)⟩
  · rintro ⟨i,rfl⟩
    exact (mem_filter.mp (pick x i).property).2

theorem two_of_cover [Fintype E] [Fintype C] (A B : G.Painting C) (e : W → V)
    (two : ∀ x, (univ.filter fun c => ¬ A.hit c (e x)).card = 2) :
    ∀ x, (univ.filter fun c => ¬ B.hit c (e x)).card = 2 := by
  intro x
  have eq := (missing B (e x)).trans (missing A (e x)).symm
  exact (Nat.add_left_cancel eq).trans (two x)

variable {A : G.Painting C} {e : W → V} (s : Slots A e) (f : V → Equiv.Perm C)
    (h : Consistent A f)

def Slots.move : Slots (recolor A f h) e where
  color x := f (e x.1) (s.color x)
  inj x := (f (e x)).injective.comp (s.inj x)
  exact_free x c := by
    rw [recolor_hit,s.exact_free]
    exact exists_congr fun _ => (f (e x)).eq_symm_apply

theorem Slots.move_color (x : W × Fin 2) :
    (s.move f h).color x = f (e x.1) (s.color x) := rfl

end
end MultiTotal.Bits

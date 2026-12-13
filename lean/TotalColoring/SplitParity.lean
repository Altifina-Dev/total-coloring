import TotalColoring.SplitEdges
import Mathlib.Tactic.Tauto

/-! A short even set of edges suffices for the division argument.
A route from a root to a vertex is recorded by its edge set and
the parities at its ends. There is no need to order its edges. -/

namespace TotalColoring.Split

open Finset
open scoped Classical
noncomputable section

variable {E W : Type} [DecidableEq E] [DecidableEq W] (R : W → E → Prop)

def deg (A : Finset E) (x : W) := (A.filter (R x)).card

def EvenSet (A : Finset E) := ∀ x, Even (deg R A x)

def Ends (e : E) (x y : W) := x ≠ y ∧ ∀ z, R z e ↔ z = x ∨ z = y

def Route (A : Finset E) (x y : W) := ∀ z,
  (deg R A z + (if z = x then 1 else 0) + (if z = y then 1 else 0)) % 2 = 0

def diff (A B : Finset E) := (A \ B) ∪ (B \ A)

theorem diff_sub (A B : Finset E) : diff A B ⊆ A ∪ B := by
  intro e h
  exact mem_union.mpr ((mem_union.mp h).imp (fun a => (mem_sdiff.mp a).1)
    (fun b => (mem_sdiff.mp b).1))

theorem diff_card (A B : Finset E) : (diff A B).card ≤ A.card + B.card :=
  (card_le_card (diff_sub A B)).trans (card_union_le _ _)

omit [DecidableEq W] in
theorem deg_diff (A B : Finset E) (z : W) :
    deg R (diff A B) z + 2 * deg R (A ∩ B) z = deg R A z + deg R B z := by
  let X := A.filter (R z)
  let Y := B.filter (R z)
  have eq : (diff A B).filter (R z) = (X \ Y) ∪ (Y \ X) := by
    ext e
    simp only [X, Y, diff, mem_filter, mem_union, mem_sdiff]
    tauto
  have meet : (A ∩ B).filter (R z) = X ∩ Y := by
    ext e
    simp only [X, Y, mem_filter, mem_inter]
    tauto
  have apart : Disjoint (X \ Y) (Y \ X) := disjoint_left.mpr
    fun _ h g => (mem_sdiff.mp h).2 (mem_sdiff.mp g).1
  unfold deg
  rw [eq, meet, card_union_of_disjoint apart]
  change _ = X.card + Y.card
  have a := card_sdiff_add_card_inter X Y
  have b := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at b
  omega

variable {R} {x y z : W} {A B : Finset E} {e : E}

omit [DecidableEq E] in
theorem route_empty (R : W → E → Prop) (x : W) : Route R ∅ x x := by
  intro z
  simp only [deg, filter_empty, card_empty]
  split <;> decide

omit [DecidableEq E] in
theorem Ends.route (h : Ends R e x y) : Route R {e} x y := by
  intro u
  by_cases a : u = x
  · have b : u ≠ y := fun eq => h.1 (a.symm.trans eq)
    have yes := (h.2 u).mpr (.inl a)
    simp only [deg, filter_singleton, yes, ite_true, card_singleton, ite_eq_left a, ite_eq_right b]
  by_cases b : u = y
  · have yes := (h.2 u).mpr (.inr b)
    simp only [deg, filter_singleton, yes, ite_true, card_singleton, ite_eq_right a, ite_eq_left b]
  have no := mt (h.2 u).mp (not_or.mpr ⟨a,b⟩)
  simp [deg, filter_singleton, no, a, b]

theorem Route.extend (a : Route R A x y) (b : Route R B y z) :
    Route R (diff A B) x z := by
  intro u
  have ha := a u
  have hb := b u
  have hc := deg_diff R A B u
  omega

theorem Route.close (a : Route R A x y) (b : Route R B x y) :
    EvenSet R (diff A B) := by
  intro u
  have ha := a u
  have hb := b u
  have hc := deg_diff R A B u
  rw [Nat.even_iff]
  omega

end
end TotalColoring.Split

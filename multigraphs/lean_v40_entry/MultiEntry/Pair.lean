import MultiCopies.Vertical
import MultiTotalNext.RoundReserve

/-! Join the two copies at precisely the vertices that lost two
incidences. A name of such a join is the original vertex itself. -/

namespace MultiTotal.Entry

open Finset Layers
open scoped Classical

def pair (V : Type) : Graph (Bool × V) V where
  a x := (false,x)
  b x := (true,x)
  ne x := by simp

variable {V E : Type}

theorem pair_cross (W : Finset V) :
    ∀ x ∈ W, ((pair V).a x).1 ≠ ((pair V).b x).1 := by
  intro x _
  exact Bool.false_ne_true

@[simp] theorem pair_inc (k : Bool) (x y : V) :
    (pair V).Inc (k,x) y ↔ y = x := by
  cases k <;> simp [Graph.Inc, pair]

variable [DecidableEq V]

theorem pair_mult [Fintype V] (W : Finset V) (x y : Bool × V) :
    ((pair V).bundle x y ∩ W).card ≤ 1 := by
  have name (e : V) (he : e ∈ (pair V).bundle x y ∩ W) : e = x.2 := by
    have mem := (mem_inter.mp he).1
    simp only [Graph.bundle, mem_filter, mem_univ, true_and] at mem
    exact (pair_inc x.1 x.2 e).mp mem.2.1
  exact card_le_one.mpr fun e he f hf => (name e he).trans (name f hf).symm

theorem pair_star (W : Finset V) (k : Bool) (x : V) :
    ((pair V).star W (k,x)).card = if x ∈ W then 1 else 0 := by
  by_cases hx : x ∈ W
  · rw [ite_eq_left hx, card_eq_one]
    refine ⟨x, ?_⟩
    ext y
    rw [Graph.mem_star, pair_inc, mem_singleton]
    exact ⟨And.right, fun h => ⟨h.symm ▸ hx,h⟩⟩
  · rw [ite_eq_right hx, card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro y hy
    rw [Graph.mem_star, pair_inc] at hy
    exact hx (hy.2 ▸ hy.1)

variable [Fintype E] [DecidableEq E]

theorem pair_degree (G : Graph V E) (D : Finset E) (W : Finset V) {d : ℕ}
    (x : V) (reg : G.deg x = d) (loss : (G.star D x).card = if x ∈ W then 2 else 1)
    (k : Bool) :
    ((graph G (pair V)).star (active Bool (univ \ D) W) (k,x)).card = d-1 := by
  have sum := Factor.star_sub G (subset_univ D) x
  change _ + _ = G.deg x at sum
  rw [reg, loss] at sum
  rw [active_degree, pair_star]
  by_cases hx : x ∈ W <;> simp only [hx, ite_true, ite_false] at sum ⊢ <;> omega

theorem pair_removed (D : Finset E) (W : Finset V) :
    copies Bool V (univ : Finset E) \ active Bool (univ \ D) W ⊆ active Bool D W := by
  rintro (⟨k,e⟩ | x) h <;> simp_all

theorem pair_added (D : Finset E) (W : Finset V) :
    active Bool (univ \ D) W \ copies Bool V (univ : Finset E) ⊆ active Bool D W := by
  rintro (⟨k,e⟩ | x) h <;> simp_all

end MultiTotal.Entry

import MultiTotal.PaletteGraph
import Overfull.Completion
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A walk in the multigraph chooses a physical edge for each step of a
walk in the simple support. The choices at repeated steps are independent. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E)

/-- The simple support has exactly the pairs joined by at least one edge. -/
def support : SimpleGraph V where
  Adj x y := (G.bundle x y).Nonempty
  symm := by
    refine ⟨?_⟩
    rintro x y ⟨e, he⟩
    obtain ⟨_, ne, hx, hy⟩ := mem_filter.mp he
    exact ⟨e, mem_filter.mpr ⟨mem_univ _, ne.symm, hy, hx⟩⟩
  loopless := by
    refine ⟨?_⟩
    rintro x ⟨e, he⟩
    exact (mem_filter.mp he).2.1 rfl

variable [Fintype V]

/-- At step i the chosen edge must join consecutive vertices i and i+1. -/
abbrev NamedWalk (L : ℕ) (u v : V) :=
  Σ p : ↥(G.support.finsetWalkLength L u v),
    (i : Fin L) → ↥(G.bundle (p.val.getVert i.val) (p.val.getVert (i.val + 1)))

def namedWalkCount (L : ℕ) (u v : V) := Fintype.card (G.NamedWalk L u v)

theorem namedWalkCount_le {t : ℕ} (hm : G.mu ≤ t) (L : ℕ) (u v : V) :
    G.namedWalkCount L u v ≤ (G.support.finsetWalkLength L u v).card * t ^ L := by
  unfold namedWalkCount NamedWalk
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _p : ↥(G.support.finsetWalkLength L u v), t ^ L := by
      refine sum_le_sum fun p _ => ?_
      rw [Fintype.card_pi]
      calc
        _ ≤ ∏ _i : Fin L, t := by
          refine prod_le_prod fun i _ => ?_
          rw [Fintype.card_coe]
          exact (G.bundle_le _ _).trans hm
        _ = _ := by simp
    _ = _ := by simp

/-- Convert a lower bound counting edge copies to a lower bound counting
vertex sequences. The coefficient is capped at one for Overfull Theorem 5.1. -/
theorem support_walk_bound {t L m : ℕ} {b : ℝ} (ht : 0 < t) (hm : G.mu ≤ t)
    {u v : V} (walks : b * (m : ℝ) ^ (L - 1) ≤ G.namedWalkCount L u v) :
    min 1 (b / (t : ℝ) ^ L) * (m : ℝ) ^ (L - 1) ≤
      (G.support.finsetWalkLength L u v).card := by
  have bound : (G.namedWalkCount L u v : ℝ) ≤
      (G.support.finsetWalkLength L u v).card * (t : ℝ) ^ L := by
    exact_mod_cast G.namedWalkCount_le hm L u v
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (pow_nonneg (Nat.cast_nonneg m) _))
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr ht) L)).mpr (walks.trans bound)

end
end MultiTotal.Graph

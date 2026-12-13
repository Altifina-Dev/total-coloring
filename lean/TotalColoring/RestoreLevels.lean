import TotalColoring.RestoreRate
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Section 5. A boundary is tested in both directions. Its rows
count choices directed into the part. The degree levels count each
source in the part once for each of its possible outgoing choices. -/

namespace TotalColoring.Restore

open Finset

variable {V : Type} (U : Finset V) (X : V → Finset V)

def arcs := (U.sigma X).map (Equiv.sigmaEquivProd V V).toEmbedding

def reverse := (arcs U X).map (Equiv.prodComm V V).toEmbedding

@[simp] theorem mem_arcs {e : V × V} : e ∈ arcs U X ↔ e.1 ∈ U ∧ e.2 ∈ X e.1 := by
  rw [arcs, mem_map_equiv, mem_sigma]
  rfl

@[simp] theorem mem_reverse {e : V × V} : e ∈ reverse U X ↔ e.2 ∈ U ∧ e.1 ∈ X e.2 := by
  rw [reverse, mem_map_equiv, mem_arcs]
  rfl

theorem arcs_card : (arcs U X).card = ∑ x ∈ U, (X x).card := by
  rw [arcs, card_map, card_sigma]

theorem reverse_card : (reverse U X).card = ∑ x ∈ U, (X x).card := by
  rw [reverse, card_map, arcs_card]

def level (j : ℕ) := U.filter fun x => j < (X x).card

variable {A : Finset (Finset V)} {m : ℝ} {d : ℕ}

theorem reverse_measured (rows : ∀ x ∈ U, X x ∈ A ∨ X x = ∅) (size : (U.card : ℝ) ≤ m) :
    Measured A (reverse U X) m := by
  refine ⟨↥U, inferInstance, fun x => X x.val, ?_, fun x => rows x.val x.property, ?_⟩
  · simpa only [Fintype.card_coe] using size
  · intro f
    rw [sum_finset_product_right _ U X (fun _ => mem_reverse U X)]
    exact (sum_attach U (fun x => ∑ y ∈ X x, f y)).symm

theorem arcs_measured (levels : ∀ j < d, level U X j ∈ A ∨ level U X j = ∅)
    (low : ∀ x ∈ U, (X x).card ≤ d) (size : (d : ℝ) ≤ m) :
    Measured A (arcs U X) m := by
  refine ⟨↥(range d), inferInstance, fun j => level U X j.val, ?_,
    fun j => levels j.val (mem_range.mp j.property), ?_⟩
  · simpa only [Fintype.card_coe, card_range] using size
  · intro f
    rw [sum_finset_product _ U X (fun _ => mem_arcs U X)]
    refine Eq.trans ?_ (sum_attach (range d) (fun j => ∑ x ∈ level U X j, f x)).symm
    simp only [level, sum_filter]
    rw [sum_comm (s := range d) (t := U)]
    apply sum_congr rfl
    intro x hx
    have eq : ((range d).filter fun j => j < (X x).card) = range (X x).card := by
      ext j
      rw [mem_filter, mem_range, mem_range]
      exact ⟨And.right, fun h => ⟨h.trans_le (low x hx), h⟩⟩
    rw [← sum_filter, eq, sum_const, sum_const, card_range]

end TotalColoring.Restore

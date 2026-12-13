import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Section 9. A conflict pair or an isolated slot is a possible Hall
representative for its vertices. Any k vertices contribute 2k slots,
and each representative accounts for at most two of them. -/

namespace TotalColoring.LateChoice

open Finset
open scoped Classical

/-- Select one of two slots at each vertex while avoiding a matching
of forbidden pairs. A conflict within one vertex is allowed. -/
theorem two_slots {W : Type*} [Fintype W] (R : W × Fin 2 → W × Fin 2 → Prop)
    (symm : ∀ s t, R s t → R t s) (irrefl : ∀ s, ¬R s s)
    (one : ∀ s t u, R s t → R s u → t = u) :
    ∃ pick : W → Fin 2, ∀ x y, ¬R (x, pick x) (y, pick y) := by
  let block (s : W × Fin 2) := insert s (univ.filter (R s))
  have small (s : W × Fin 2) : (block s).card ≤ 2 := by
    have single : (univ.filter (R s)).card ≤ 1 :=
      card_le_one.mpr fun t ht u hu => one s t u (mem_filter.mp ht).2 (mem_filter.mp hu).2
    exact (card_insert_le _ _).trans (Nat.add_le_add_right single 1)
  have sub (s t) (h : R s t) : block s ⊆ block t := by
    intro u hu
    rcases mem_insert.mp hu with eq | hit
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, eq ▸ symm s t h⟩)
    · exact mem_insert.mpr (.inl (one s u t (mem_filter.mp hit).2 h))
  let row (x : W) := univ.image (fun i : Fin 2 => block (x, i))
  have hall (Y : Finset W) : Y.card ≤ (Y.biUnion row).card := by
    let B := Y.biUnion row
    have cover : Y ×ˢ (univ : Finset (Fin 2)) ⊆ B.biUnion id := by
      rintro ⟨x, i⟩ h
      have inside : block (x, i) ∈ B := mem_biUnion.mpr
        ⟨x, (mem_product.mp h).1, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
      exact mem_biUnion.mpr ⟨_, inside, mem_insert_self _ _⟩
    have bound (b) (hb : b ∈ B) : (id b).card ≤ 2 := by
      obtain ⟨x, _, hit⟩ := mem_biUnion.mp hb
      obtain ⟨i, _, rfl⟩ := mem_image.mp hit
      exact small (x, i)
    have count := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum bound))
    rw [card_product, card_univ, Fintype.card_fin, sum_const, smul_eq_mul] at count
    change Y.card ≤ B.card
    omega
  obtain ⟨f, inj, good⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  have rep (x : W) : ∃ i : Fin 2, block (x, i) = f x := by
    obtain ⟨i, _, eq⟩ := mem_image.mp (good x)
    exact ⟨i, eq⟩
  choose pick eq using rep
  refine ⟨pick, ?_⟩
  intro x y h
  have same := Subset.antisymm (sub _ _ h) (sub _ _ (symm _ _ h))
  rw [eq, eq] at same
  obtain rfl := inj same
  exact irrefl _ h

variable {V C : Type*} (J : SimpleGraph V) (Y : Finset V)

/-- A conflict is an edge of the waiting graph with equal slot colors. -/
def conflict (color : ↥Y × Fin 2 → C) (s t : ↥Y × Fin 2) : Prop :=
  J.Adj s.1.val t.1.val ∧ color s = color t

theorem choose_slots (color : ↥Y × Fin 2 → C)
    (sparse : ∀ s, (univ.filter (conflict J Y color s)).card ≤ 1) :
    ∃ pick : ↥Y → Fin 2, ∀ x y : ↥Y, J.Adj x.val y.val →
      color (x, pick x) ≠ color (y, pick y) := by
  obtain ⟨pick, ok⟩ := two_slots (conflict J Y color)
    (fun _ _ h => ⟨h.1.symm, h.2.symm⟩) (fun _ h => h.1.ne rfl)
    (fun s t u h₁ h₂ => card_le_one.mp (sparse s) t (mem_filter.mpr ⟨mem_univ _, h₁⟩)
      u (mem_filter.mpr ⟨mem_univ _, h₂⟩))
  exact ⟨pick, fun x y adj eq => ok x y ⟨adj, eq⟩⟩

end TotalColoring.LateChoice

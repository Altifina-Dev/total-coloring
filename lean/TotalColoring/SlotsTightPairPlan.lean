import TotalColoring.SlotsMixedBipartite

/-!
# Realizing the tight bipartite slot counts

The number of designated slots is the integer part of half the total
absolute discrepancy. Restricting the corrections to an even total
suffices for designation. Each designated slot is also available in
the original correction vector. This lets us plan before constructing
a complete vertex coloring or invoking the parity identity.
-/

namespace TotalColoring.AssignedCore

open Finset
open scoped Classical
open private subcounts from TotalColoring.SlotsBipartitePlan
open private slot_fiber from TotalColoring.SlotsOrdinary

theorem tight_plan_of_le {q m n k p s : ℕ} (φ : Fin q → ℤ)
    (total : 2 * k ≤ ∑ c, (φ c).natAbs)
    (correction : ∀ c, (φ c).natAbs ≤ p)
    (low : k ≤ min m n) (high : max m n ≤ 6 * s) (fresh : k + 2 * s ≤ q) :
    Nonempty (TightPlan φ m n k p) := by
  obtain ⟨t, count, le⟩ := subcounts (fun c => (φ c).natAbs) total
  let ψ (c) := if φ c < 0 then -(t c : ℤ) else (t c : ℤ)
  have size (c) : (ψ c).natAbs = t c := by unfold ψ; split <;> omega
  have signs (c) : (-ψ c).toNat ≤ (-φ c).toNat ∧ (ψ c).toNat ≤ (φ c).toNat := by
    have := le c
    unfold ψ
    split <;> omega
  have eq : (∑ c, (ψ c).natAbs) = 2 * k := (sum_congr rfl fun c _ => size c).trans count
  obtain ⟨r⟩ := exists_tight_plan ψ eq (fun c => (size c).trans_le ((le c).trans (correction c)))
    low high fresh
  obtain ⟨x, y, sum, hx, hy⟩ := r.designated
  exact ⟨⟨r.left, r.right, r.sumLeft, r.sumRight, r.apart, r.capLeft, r.capRight,
    x, y, sum, fun c => ⟨(hx c).1.trans (signs c).1, (hx c).2⟩,
    fun c => ⟨(hy c).1.trans (signs c).2, (hy c).2⟩⟩⟩

theorem slot_names {q : ℕ} {Y : Type} [Fintype Y] (u : Fin q → ℕ)
    (size : (∑ c, u c) = Fintype.card Y) :
    ∃ name : Y → Fin q, ∀ c, (univ.filter fun y => name y = c).card = u c := by
  let e : Y ≃ Σ i, Fin (u i) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sigma]; simpa using size.symm)
  refine ⟨fun y => (e y).1, fun c => ?_⟩
  rw [← slot_fiber u c]
  apply card_bij (fun y _ => e y)
  · exact fun _ hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
  · exact fun _ _ _ _ eq => e.injective eq
  · intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, rfl⟩

end TotalColoring.AssignedCore

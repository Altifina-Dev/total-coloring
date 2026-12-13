import TotalColoring.FlowConflictMass

/-! Direct transfers end outside the live set. Thus the capacity
bound for the long transfers pays for all conflicts of live ends. -/

namespace TotalColoring.Flow.Table

open Finset FlowChoice
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] {S : C → Finset V} {n : ℕ}
    (U : Table S n) (live : Finset V) {u : ℝ}
    (off : ∀ i a, 0 < U.law.atom i a → a.2 = none → a.1 ∉ live) (cap : U.EndCap u)

include off cap

theorem live_end_mass (c : C) (y : V) :
    U.hitMass (fun j b => c = j.1 ∧ b.1 ∈ live ∧ y = b.1) ≤ u := by
  let f (e : C) (v : V) : ℝ := if c = e then if y = v then 1 else 0 else 0
  have pos (e v) : 0 ≤ f e v := by unfold f; split_ifs <;> norm_num
  have total : ∑ e, ∑ v, f e v = 1 := by
    rw [sum_eq_single c]
    · simp [f]
    · intro e _ ne
      simp [f, ne.symm]
    · simp
  have bound := U.mean_endpoint cap f pos
  rw [total, one_mul] at bound
  refine le_trans ?_ bound
  unfold hitMass chance mean
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro b _
  have nn : 0 ≤ endpoint f j b := by unfold endpoint; split <;> first | exact pos _ _ | exact le_rfl
  split
  next hit =>
    obtain ⟨eq, inside, same⟩ := hit
    rcases (U.law.nonneg j b).eq_or_lt with zero | hp
    · rw [← zero, mul_zero]
    have some : b.2.isSome := Option.isSome_iff_ne_none.mpr (fun hm => off j b hp hm inside)
    rw [endpoint, ite_eq_left some, show f j.1 b.1 = 1 by simp [f, eq, same], one_mul]
  next => exact mul_nonneg nn (U.law.nonneg _ _)

theorem shared_end_mass (a : Pick V n) :
    U.hitMass (fun _ b => a.1 ∈ live ∧ b.1 ∈ live ∧ a.1 = b.1) ≤ Fintype.card C * u := by
  rw [← card_univ]
  refine U.hitMass_cover _ (univ : Finset C)
    (fun c j b => c = j.1 ∧ b.1 ∈ live ∧ a.1 = b.1) ?_
    (fun c _ => U.live_end_mass live off cap c a.1)
  exact fun j _ _ hit => ⟨j.1, mem_univ _, rfl, hit.2⟩

theorem adjacent_end_mass (near : V → V → Prop) {d : ℕ} (un : 0 ≤ u)
    (degree : ∀ x ∈ live, (live.filter (near x)).card ≤ d) (i : Index S) (a : Pick V n) :
    U.hitMass (fun j b => i.1 = j.1 ∧ a.1 ∈ live ∧ b.1 ∈ live ∧ near a.1 b.1) ≤ d * u := by
  by_cases present : a.1 ∈ live
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degree a.1 present)) un)
    refine U.hitMass_cover _ (live.filter (near a.1))
      (fun y j b => i.1 = j.1 ∧ b.1 ∈ live ∧ y = b.1) ?_
      (fun y _ => U.live_end_mass live off cap i.1 y)
    exact fun _ b _ hit => ⟨b.1, mem_filter.mpr hit.2.2, hit.1, hit.2.2.1, rfl⟩
  simp [hitMass, chance, present, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) un]

end TotalColoring.Flow.Table

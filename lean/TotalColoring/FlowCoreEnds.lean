import TotalColoring.FlowConflictMass
import TotalColoring.FlowTests

/-! Section 7, Step 4. Count only long transfers into the specified
core. Each count is a count of the starting variables, even when
two transfers have identical endpoints. -/

namespace TotalColoring.Flow

open Finset FlowChoice
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype C] {S : C → Finset V} {n : ℕ}

def coreColor (x : Index S → Pick V n) (X : Finset V) (c : C) :=
  univ.filter fun i => i.1 = c ∧ (x i).2.isSome ∧ (x i).1 ∈ X

def coreAll (x : Index S → Pick V n) (X : Finset V) :=
  univ.filter fun i => (x i).2.isSome ∧ (x i).1 ∈ X

def CoreCounts (K : Finset (Finset V)) (k l : ↥K → ℕ) (x : Index S → Pick V n) : Prop :=
  (∀ X : K, ∀ c, (coreColor x X.val c).card ≤ k X) ∧
  (∀ X : K, (coreAll x X.val).card ≤ l X)

namespace Table

variable [Fintype V] (T : Table S n) {u : ℝ} (cap : T.EndCap u)

include cap

theorem core_color_mass (X : Finset V) (c : C) :
    T.hitMass (fun i a => i.1 = c ∧ a.2.isSome ∧ a.1 ∈ X) ≤ X.card * u := by
  let f (e : C) (y : V) : ℝ := if e = c then if y ∈ X then 1 else 0 else 0
  have pos (e y) : 0 ≤ f e y := by unfold f; split_ifs <;> norm_num
  have total : ∑ e, ∑ y, f e y = (X.card : ℝ) := by
    rw [sum_eq_single c]
    · simp [f]
    · intro e _ ne
      simp [f, ne]
    · simp
  have bound := T.mean_endpoint cap f pos
  rw [total] at bound
  refine le_trans (le_of_eq ?_) bound
  unfold hitMass chance mean
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  by_cases col : i.1 = c <;> by_cases long : a.2.isSome <;> by_cases hit : a.1 ∈ X <;>
    simp [endpoint, f, col, long, hit]

theorem core_total_mass (X : Finset V) :
    T.hitMass (fun _ a => a.2.isSome ∧ a.1 ∈ X) ≤ Fintype.card C * X.card * u := by
  rw [mul_assoc, ← card_univ]
  refine T.hitMass_cover _ (univ : Finset C)
    (fun c i a => i.1 = c ∧ a.2.isSome ∧ a.1 ∈ X) ?_
    (fun c _ => T.core_color_mass cap X c)
  exact fun i _ _ hit => ⟨i.1, mem_univ _, rfl, hit⟩

end Table
end
end TotalColoring.Flow

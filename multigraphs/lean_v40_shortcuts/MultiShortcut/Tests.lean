import MultiShortcut.Data
import MultiStep.Exceptional

/-! The additional tests are determined by the reserve. Every
live vertex belongs to at most one assigned set. -/

namespace MultiTotal.Shortcut

open Finset Matrix TotalColoring.StoppedWalk Walk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {A B : I → Finset V} {S : Finset V}
    {d γ u L ε η : ℝ} {μ : ℕ}

def tests (S : Finset V) (E : V → Option I) :=
  univ.image fun i => S.filter fun x => E x = some i

omit [Fintype V] in
theorem test_frequency (S : Finset V) (E : V → Option I) (x : V) :
    ((tests S E).filter fun U => x ∈ U).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro U hu T ht
  obtain ⟨hu,hx⟩ := mem_filter.mp hu
  obtain ⟨ht,hy⟩ := mem_filter.mp ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  rw [Option.some.inj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)]

namespace Data

variable (p : Data G R A B S d γ u L μ)

local notation "Q" => reserve A B (actual G R u)
local notation "m" => coreMass G R A B u

include p

theorem plain {x : V} (hx : x ∈ S) (h : assign S (m) ε x = none) (i : I) :
    ∑ y ∈ A i ∪ B i, (Q) x y ≤ ε := by
  simp only [reserve_live A B S _ p.zones hx]
  exact unassigned hx h i

omit [Fintype I] in
theorem total_mass (i : I) :
    ∑ x, (m) x i = ∑ x ∈ A i ∪ B i, ((G.star R x).card:ℝ) / u := by
  unfold coreMass
  rw [Finset.sum_comm (f := fun x y => actual G R u x y)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl (fun x _ => p.base_kernel.flip x y), actual_row]

theorem class_bound
    (total : ∀ i, ∑ x ∈ A i ∪ B i, ((G.star R x).card:ℝ) / u ≤ 4*η*d)
    (ep : 0 < ε) (i : I) :
    ((S.filter fun x => assign S (m) ε x = some i).card : ℝ) ≤ 4*η*d / ε := by
  let Z := S.filter fun x => assign S (m) ε x = some i
  rw [le_div_iff₀ ep]
  calc
    _ = ∑ _x ∈ Z, ε := by simp [Z]
    _ ≤ ∑ x ∈ Z, (m) x i :=
      sum_le_sum fun _ hx => (assigned (mem_filter.mp hx).2).2.le
    _ ≤ ∑ x, (m) x i := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) fun x _ _ => sum_nonneg fun y _ => p.base_kernel.nn x y
    _ ≤ _ := (p.total_mass i).trans_le (total i)

theorem test_size
    (total : ∀ i, ∑ x ∈ A i ∪ B i, ((G.star R x).card:ℝ) / u ≤ 4*η*d)
    (ep : 0 < ε) (small : 4*η ≤ ε) (T : Finset V) (ht : T ∈ tests S (assign S (m) ε)) :
    T ⊆ S ∧ (T.card:ℝ) ≤ d := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  refine ⟨filter_subset _ _,(p.class_bound total ep i).trans ?_⟩
  rw [div_le_iff₀ ep,mul_comm d]
  exact mul_le_mul_of_nonneg_right small p.dp.le

end Data
end
end MultiTotal.Shortcut

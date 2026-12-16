import MultiStep.Reserve

/-! Exceptional starts are assigned before any change in the reserve.
The choice depends only on the initial weights from live vertices to
cores. It is valid after every change preserving those sums. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {D : V → ℝ} {A B : I → Finset V} {S : Finset V}
    {d N γ η u t l ε : ℝ}

def assign (S : Finset V) (m : V → I → ℝ) (ε : ℝ) (x : V) : Option I :=
  if h : x ∈ S ∧ ∃ i, ε < m x i then some h.2.choose else none

omit [Fintype V] in
theorem assigned {m : V → I → ℝ} {x : V} {i : I} (h : assign S m ε x = some i) :
    x ∈ S ∧ ε < m x i := by
  unfold assign at h
  split at h
  next ok =>
    cases Option.some.inj h
    exact ⟨ok.1, ok.2.choose_spec⟩
  next => contradiction

omit [Fintype V] in
theorem unassigned {m : V → I → ℝ} {x : V} (hx : x ∈ S) (h : assign S m ε x = none)
    (i : I) : m x i ≤ ε := by
  by_contra! hi
  rw [assign, dite_eq_left (show x ∈ S ∧ ∃ j, ε < m x j from ⟨hx,i,hi⟩)] at h
  contradiction

def coreMass (G : Graph V E) (R : Finset E) (A B : I → Finset V) (u : ℝ) (x : V) (i : I) :=
  ∑ y ∈ A i ∪ B i, actual G R u x y

namespace ReserveData

variable (p : ReserveData G R D A B S d N γ η u t l)

include p

omit [Fintype I] in
theorem total_mass (i : I) : ∑ x, coreMass G R A B u x i ≤ 4 * η * d := by
  unfold coreMass
  rw [Finset.sum_comm (f := fun x y => actual G R u x y)]
  have sym (y : V) : ∑ x, actual G R u x y = ((G.star R y).card : ℝ) / u := by
    have e (x : V) : actual G R u x y = actual G R u y x :=
      congrArg (fun M : Matrix V V ℝ => M y x) (actual_sym G R u)
    rw [sum_congr rfl (fun x _ => e x), actual_row]
  simp_rw [sym]
  rw [sum_union (p.zones.ab i)]
  have a := (p.pairs i).left
  have b := (p.pairs i).right
  linarith only [p.scale.total (A i) a.split a.size a.total,
    p.scale.total (B i) b.split b.size b.total]

theorem class_bound {m : V → I → ℝ} (same : ∀ x ∈ S, ∀ i, m x i = coreMass G R A B u x i)
    (ep : 0 < ε) (i : I) :
    ((S.filter fun x => assign S m ε x = some i).card : ℝ) ≤ 4 * η * d / ε := by
  let Z := S.filter fun x => assign S m ε x = some i
  rw [le_div_iff₀ ep]
  calc
    _ = ∑ _x ∈ Z, ε := by simp [Z]
    _ ≤ ∑ x ∈ Z, coreMass G R A B u x i := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hx, h⟩ := mem_filter.mp hx
      rw [← same x hx]
      exact (assigned h).2.le
    _ ≤ ∑ x, coreMass G R A B u x i := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) fun x _ _ => sum_nonneg fun y _ => p.kbase.nn x y
    _ ≤ _ := p.total_mass i

theorem ordinary {m : V → I → ℝ} (same : ∀ x ∈ S, ∀ i, m x i = coreMass G R A B u x i)
    {x : V} (hx : x ∈ S) (h : assign S m ε x = none) (i : I) :
    ∑ y ∈ A i ∪ B i, step A B (actual G R u) x y ≤ ε := by
  have ok := unassigned hx h i
  rw [same x hx i] at ok
  simp only [step_live A B S _ p.zones hx]
  exact ok

end ReserveData
end
end MultiTotal.Walk

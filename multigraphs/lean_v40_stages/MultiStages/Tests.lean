import MultiTotalNext.RoundReadsFees
import MultiTotalNext.PruneBoundary

/-! A family of test functions with bounded support and incidence.
The conclusion is a predicate on the vector of charges at the vertices.
Combining two such families will yield one shared vector. -/

namespace MultiTotal.Protect

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]

def Testable (G : Graph V E) (S : I → Finset V) (d p : ℕ) (C : ℝ)
    (P : (V → ℕ) → Prop) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (w : J → V → ℝ) (sing : J → Prop) (m : J → ℝ),
    (∀ j, (univ.filter fun x => w j x ≠ 0).card ≤ d^p) ∧
    (∀ x, (univ.filter fun j => w j x ≠ 0).card ≤ d^p) ∧
    (∀ j x, 0 ≤ w j x ∧ w j x ≤ 1) ∧
    (∀ j, (3/(d:ℝ)) * (∑ x, w j x * fees G (fun i => G.boundary (S i)) x) ≤ m j) ∧
    (∀ j, m j ≤ if sing j then 6 else C*d) ∧
    ∀ f : V → ℕ, (∀ j, ∑ x, w j x * f x ≤ m j + error d (sing j)) → P f

def testSet (U : Finset V) (x : V) : ℝ := if x ∈ U then 1 else 0

theorem testSet_sum (U : Finset V) (f : V → ℕ) :
    ∑ x, testSet U x * f x = ∑ x ∈ U, (f x:ℝ) := by
  rw [← sum_subset (subset_univ U) (f := fun x => testSet U x *
    (f x:ℝ)) (fun x _ hx => by simp [testSet,hx])]
  exact sum_congr rfl fun x hx => by simp [testSet,hx]

omit [Fintype V] in
theorem testSet_ne (U : Finset V) (x : V) : testSet U x ≠ 0 ↔ x ∈ U := by
  by_cases a : x ∈ U <;> simp [testSet,a]

theorem testable_sets {G : Graph V E} {S : I → Finset V} {d p : ℕ} {C : ℝ}
    {J : Type} [Fintype J] (T : J → Finset V) (sing : J → Prop) (m : J → ℝ)
    (size : ∀ j, (T j).card ≤ d^p)
    (load : ∀ x, (univ.filter fun j => x ∈ T j).card ≤ d^p)
    (avg : ∀ j, (3/(d:ℝ)) * (∑ x ∈ T j, (fees G (fun i => G.boundary (S i)) x:ℝ)) ≤ m j)
    (cap : ∀ j, m j ≤ if sing j then 6 else C*d)
    {P : (V → ℕ) → Prop}
    (imp : ∀ f : V → ℕ, (∀ j, ∑ x ∈ T j, (f x:ℝ) ≤ m j + error d (sing j)) → P f) :
    Testable G S d p C P := by
  refine ⟨J,inferInstance,fun j => testSet (T j),sing,m,?_,?_,?_,?_,cap,?_⟩
  · intro j
    have eq : (univ.filter fun x => testSet (T j) x ≠ 0) = T j := by ext; simp [testSet_ne]
    rw [eq]
    exact size j
  · intro x
    have eq : (univ.filter fun j => testSet (T j) x ≠ 0) =
        univ.filter fun j => x ∈ T j := by ext; simp [testSet_ne]
    rw [eq]
    exact load x
  · intro j x
    simp only [testSet]
    split <;> norm_num
  · intro j
    rw [testSet_sum]
    exact avg j
  · intro f h
    exact imp f fun j => (testSet_sum _ _).ge.trans (h j)

end
end MultiTotal.Protect

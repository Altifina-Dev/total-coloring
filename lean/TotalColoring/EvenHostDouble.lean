import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Restoring regularity by a matching between copies

Only the used representatives receive a new edge. Count the neighbors
in the other layer to measure artificial incidences on either copy.
-/

namespace TotalColoring.EvenHost

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} (H : SimpleGraph V) (Z : Finset V)

def double : SimpleGraph (V × Bool) where
  Adj x y := (H.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ x.1 ∈ Z)
  symm.symm _ _ := by
    rintro (⟨adj, eq⟩ | ⟨eq, ne, hx⟩)
    · exact Or.inl ⟨adj.symm, eq.symm⟩
    · exact Or.inr ⟨eq.symm, ne.symm, eq ▸ hx⟩
  loopless := ⟨by intro x; simp⟩

theorem same_copy (x y : V) (b : Bool) : (double H Z).Adj (x, b) (y, b) ↔ H.Adj x y := by
  simp [double]

theorem other_copy (x y : V) (b : Bool) :
    (double H Z).Adj (x, b) (y, !b) ↔ x = y ∧ x ∈ Z := by
  cases b <;> simp [double]

variable [Fintype V]

def artificial (D : SimpleGraph (V × Bool)) [DecidableRel D.Adj] (b : Bool) (x : V) :=
  ((D.neighborFinset (x, b)).filter fun y => y.2 ≠ b).card

theorem artificial_eq (b : Bool) (x : V) :
    artificial (double H Z) b x = if x ∈ Z then 1 else 0 := by
  have eq : ((double H Z).neighborFinset (x, b)).filter (fun y => y.2 ≠ b) =
      if x ∈ Z then {(x, !b)} else ∅ := by
    ext ⟨y, c⟩
    rw [mem_filter, mem_neighborFinset]
    by_cases h : x ∈ Z <;> cases b <;> cases c <;> simp [double, h, eq_comm]
  rw [artificial, eq]
  split <;> simp

theorem artificial_sum (b : Bool) (Y : Finset V) :
    ∑ x ∈ Y, artificial (double H Z) b x = (Z ∩ Y).card := by
  simp_rw [artificial_eq]
  rw [← sum_filter]
  have eq : Y.filter (· ∈ Z) = Z ∩ Y := by ext x; simp [and_comm]
  simp [eq]

variable [DecidableRel H.Adj]

theorem double_degree (b : Bool) (x : V) :
    (double H Z).degree (x, b) = H.degree x + if x ∈ Z then 1 else 0 := by
  let j : V ↪ V × Bool := ⟨fun y => (y, b), fun _ _ h => congrArg Prod.fst h⟩
  let S := (H.neighborFinset x).map j
  have j_apply (y : V) : j y = (y, b) := rfl
  have eq : (double H Z).neighborFinset (x, b) = if x ∈ Z then insert (x, !b) S else S := by
    ext ⟨y, c⟩
    rw [mem_neighborFinset]
    by_cases h : x ∈ Z <;> cases b <;> cases c <;> simp [double, h, S, j_apply, eq_comm]
  have fresh : (x, !b) ∉ S := by cases b <;> simp [S, j_apply]
  have size : S.card = H.degree x := by simp [S]
  rw [← card_neighborFinset_eq_degree, eq]
  split <;> simp [card_insert_of_notMem fresh, size]

theorem regular {d : ℕ} (degrees : ∀ x, H.degree x + (if x ∈ Z then 2 else 1) = d) :
    (double H Z).IsRegularOfDegree (d - 1) := by
  rintro ⟨x, b⟩
  rw [double_degree]
  have h := degrees x
  by_cases hx : x ∈ Z <;> simp [hx] at h ⊢ <;> omega

end

end TotalColoring.EvenHost

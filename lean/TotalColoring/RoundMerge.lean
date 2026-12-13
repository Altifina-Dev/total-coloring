import TotalColoring.RoundLists
import TotalColoring.RoundNeighborhood

/-! A pair of matchings may be represented on one set of sites.
A sign at the component of a site decides which matching to use. -/

namespace TotalColoring.Round

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {X : Type}

def dropSites (A : SimpleGraph X) (U : Finset X) : SimpleGraph X where
  Adj x y := A.Adj x y ∧ x ∉ U ∧ y ∉ U
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := h.1.ne rfl

def losses (A : SimpleGraph X) (T : Finset X) : ℝ :=
  (T.filter fun x => free A x).card

def chain (A B : SimpleGraph X) := A ⊔ B

def mark (A B : SimpleGraph X) (x : X) := (chain A B).connectedComponentMk x

theorem same_mark {A B : SimpleGraph X} {x y : X} (h : A.Adj x y ∨ B.Adj x y) :
    mark A B x = mark A B y :=
  ConnectedComponent.sound (show (chain A B).Adj x y from h).reachable

def merge (A B : SimpleGraph X) (f : (chain A B).ConnectedComponent → Bool) : SimpleGraph X where
  Adj x y := if f (mark A B x) then A.Adj x y else B.Adj x y
  symm.symm x y h := by
    have e : A.Adj x y ∨ B.Adj x y := by split at h <;> tauto
    rw [← same_mark e]
    split at h <;> simp_all only [ite_true, Bool.false_eq_true, ite_false] <;> exact h.symm
  loopless.irrefl _ h := by split at h <;> exact h.ne rfl

end
end TotalColoring.Round

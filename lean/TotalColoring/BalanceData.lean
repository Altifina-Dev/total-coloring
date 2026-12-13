import TotalColoring.KempeSingle

/-! Section 6. The fine partition consists of the individual
parts, and the coarse partition of the paired cores. Complement
the coverage indicator on one side of each paired core. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V C : Type} {G : SimpleGraph V}

structure Grouping (fine coarse : Finset (Finset V)) (flip : V → Prop) : Prop where
  parts : ∀ S ∈ fine, ∀ T ∈ fine, S ≠ T → Disjoint S T
  cores : ∀ S ∈ coarse, ∀ T ∈ coarse, S ≠ T → Disjoint S T
  inside : ∀ S ∈ fine, ∃ U ∈ coarse, S ⊆ U
  same : ∀ S ∈ fine, ∀ x ∈ S, ∀ y ∈ S, flip x ↔ flip y

def signed (flip P : V → Prop) (x : V) := if flip x then ¬ P x else P x

def score (A : Classes G C) (flip : V → Prop) (S : Finset V) (a : C) :=
  (S.filter (signed flip (used A a))).card

variable {fine coarse : Finset (Finset V)} {flip P Q : V → Prop}

structure Double (fine coarse : Finset (Finset V)) (flip P Q : V → Prop) where
  inner : Pairing fine P Q
  outer : Pairing coarse (signed flip P) (signed flip Q)
  extends_inner : ∀ {x y}, inner.R x y → outer.R x y

theorem signed_pure (flip P Q : V → Prop) (x : V) :
    (signed flip P x ↔ ¬ signed flip Q x) ↔ (P x ↔ ¬ Q x) := by
  by_cases h : flip x <;> simp [signed, h]
  tauto

theorem signed_exchange (flip P Q t : V → Prop) :
    signed flip (exchange P Q t) = exchange (signed flip P) (signed flip Q) t := by
  funext x
  by_cases h : t x <;> simp [exchange, signed, h]

def Smooth (A : Classes G C) (fine coarse : Finset (Finset V)) (flip : V → Prop) :=
  Balanced A fine ∧ ∀ S ∈ coarse, ∀ a b, score A flip S a ≤ score A flip S b + 2

end
end TotalColoring.Kempe

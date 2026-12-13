import TotalColoring.ContactControl

/-! The two vacancy factors of the predictable cost. At a private
leaf the second factor is identically one. This sum uses only the
original record law, even when estimating a forced trial. -/

namespace TotalColoring.Selection.VacancyData

open Finset
open scoped Classical
noncomputable section

variable {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [Fintype C]
    [DecidableEq C] {R : ℕ} (W : VacancyData P Z C R) (B : BitTable P R)
    (j : Fin R) (c : C)

def firstFactor (x : Z) (z : Run P R) :=
  if W.schedule.vacant j.val (W.graph.incident x) z then 1 / W.vertex B j.val x else 0

def secondFactor (y : Z) (z : Run P R) :=
  if y ∈ W.real then
    if W.schedule.vacant j.val (W.graph.observed y c) z then 1 / W.combined B j.val y c else 0
  else 1

variable [Fintype Z]

def estimate (F : Z → Z → ℝ) (u : Z → ℝ) (z : Run P R) :=
  (∑ x ∈ W.real, ∑ y, u x * F x y * (W.firstFactor B j x z * W.secondFactor B j c y z)) /
    W.degree

end
end TotalColoring.Selection.VacancyData

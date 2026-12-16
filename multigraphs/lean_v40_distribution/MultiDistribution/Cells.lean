import MultiDistribution.Copies
import MultiDistribution.FlipCut

/-! The representative groups, high vertices and their home cells
in a single copy. The unmodified edge set A and current edge set H
are on the same host of potential names. -/

namespace MultiTotal.Distribution.Layer

open Finset
open scoped Classical
noncomputable section

variable {V E I C : Type} {G : Graph V E} {P : Layer G I}

structure Cells (Q : Copies P C) where
  A : Finset E
  W : I → Finset V
  home : V → Finset E

variable [DecidableEq V] [DecidableEq E] [Fintype E] {Q : Copies P C} (Z : Cells Q)

def reps (P : Layer G I) (J : Finset I) := J.biUnion P.B
def Cells.high (J : Finset I) := J.biUnion Z.W
def Cells.U (J : Finset I) := reps P J ∪ Z.high J
def Cells.Y [Fintype I] (X : Finset V) := X \ Z.high univ

structure Cells.Valid : Prop where
  regular : ∀ i, Z.W i ⊆ P.M
  away : ∀ i, Disjoint (Z.W i) Q.pad
  unique : ∀ i j x, x ∈ Z.W i → x ∈ Z.W j → i = j
  home_edges : ∀ i, ∀ x ∈ Z.W i, ∀ e ∈ Z.home x,
    e ∈ G.star Q.H x ∧ G.other x e ∈ P.B i
  many : ∀ i, ∀ x ∈ Z.W i, 7 * (P.k:ℝ) ≤ 40 * P.μ * (Z.home x).card
  old : ∀ x ∈ P.M, (G.star Z.A x).card = P.D
  mult : ∀ x ∈ P.M, ∀ y ∈ P.M, (G.bundle x y ∩ Z.A).card ≤ P.μ

def Cells.allHigh [Fintype I] := Z.high univ

end
end MultiTotal.Distribution.Layer

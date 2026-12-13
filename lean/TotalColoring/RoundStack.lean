import TotalColoring.RoundMerge
import TotalColoring.RoundJoint

/-! A site (i,x) is the copy of x in pair i. No edge may change
its pair. The two matchings contribute with opposite signs. -/

namespace TotalColoring.Round

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {I V : Type}

def Layered (A : SimpleGraph (I × V)) :=
  ∀ ⦃x y⦄, A.Adj x y → x.1 = y.1

def bit (A : SimpleGraph (I × V)) (i : I) (x y : V) : ℝ :=
  if A.Adj (i,x) (i,y) then 1 else 0

def diff (A B : SimpleGraph (I × V)) (i : I) (x y : V) :=
  bit A i x y - bit B i x y

def delta [Fintype I] (A B : SimpleGraph (I × V))
    (c : (chain A B).ConnectedComponent) (x y : V) :=
  ∑ i, if mark A B (i,x) = c then diff A B i x y else 0

theorem bit_symm (A : SimpleGraph (I × V)) (i : I) (x y : V) :
    bit A i x y = bit A i y x := by
  simp only [bit, A.adj_comm (i,x) (i,y)]

theorem diff_adj {A B : SimpleGraph (I × V)} {i : I} {x y : V}
    (ne : diff A B i x y ≠ 0) : (chain A B).Adj (i,x) (i,y) := by
  by_contra h
  have a : ¬ A.Adj (i,x) (i,y) := fun e => h (Or.inl e)
  have b : ¬ B.Adj (i,x) (i,y) := fun e => h (Or.inr e)
  exact ne (by simp [diff, bit, a, b])

theorem mark_layer {A B : SimpleGraph (I × V)} (a : Layered A) (b : Layered B)
    {x y : I × V} (eq : mark A B x = mark A B y) : x.1 = y.1 := by
  obtain ⟨p⟩ := ConnectedComponent.exact eq
  clear eq
  induction p with
  | nil => rfl
  | @cons u v _ edge _ ih =>
    have step : A.Adj u v ∨ B.Adj u v := edge
    exact (step.elim (fun h => a h) (fun h => b h)).trans ih

end
end TotalColoring.Round

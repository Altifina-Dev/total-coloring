import TotalColoring.BalanceChains
import TotalColoring.BalancePair
import TotalColoring.KempeParallel

/-! Section 6. Associate a sign with every component of each color
pair after both pairings. An element consists of a vertex in the
specified set and one color missing there. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V C I : Type} {G : SimpleGraph V} {fine coarse : Finset (Finset V)} {flip : V → Prop}

def holes [Fintype C] (A : Classes G C) (U : Finset V) :=
  (U ×ˢ univ).filter fun z => A.free z.2 z.1

@[simp] theorem mem_holes [Fintype C] {A : Classes G C} {U : Finset V} {z : V × C} :
    z ∈ holes A U ↔ z.1 ∈ U ∧ A.free z.2 z.1 := by
  simp [holes]

def Doubles (A : Classes G C) (fine coarse : Finset (Finset V))
    (flip : V → Prop) (pair : C ≃ I × Bool) :=
  ∀ i : I, Double fine coarse flip (used A (pair.symm (i, false))) (used A (pair.symm (i, true)))

theorem exists_doubles (A : Classes G C) (grp : Grouping fine coarse flip)
    (pair : C ≃ I × Bool) : Nonempty (Doubles A fine coarse flip pair) :=
  ⟨fun _ => Classical.choice (double_pair grp _ _)⟩

namespace Doubles

variable {A : Classes G C} {pair : C ≃ I × Bool} (D : Doubles A fine coarse flip pair)

def inner : Pairs A fine pair := fun i => (D i).inner

abbrev graph (i : I) := trails A (pair.symm (i, false)) (pair.symm (i, true)) (D i).outer

abbrev Signal := Σ i : I, (D.graph i).ConnectedComponent

def signal (i : I) (x : V) : D.Signal :=
  ⟨i, (D.graph i).connectedComponentMk x⟩

theorem signal_eq {i : I} {x y : V} (adj : (D.graph i).Adj x y) :
    D.signal i x = D.signal i y :=
  congrArg (Sigma.mk i) (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj adj)

theorem inner_le (i : I) : D.inner.graph i ≤ D.graph i :=
  fun _ _ h => h.imp_right fun h' => h'.imp_right (D i).extends_inner

def choice (f : D.Signal → Bool) (i : I) (x : V) := f (D.signal i x)

theorem compatible (f : D.Signal → Bool) : Consistent A (action pair (D.choice f)) := by
  apply action_consistent
  intro x y c edge
  apply congrArg f
  apply D.signal_eq
  rw [trails_adj]
  have eq : pair.symm ((pair c).1, (pair c).2) = c := pair.symm_apply_apply _
  cases bit : (pair c).2
  · rw [bit] at eq
    exact .inl (eq.symm ▸ edge : A.edge (pair.symm ((pair c).1, false)) x y)
  · rw [bit] at eq
    exact .inr (.inl (eq.symm ▸ edge : A.edge (pair.symm ((pair c).1, true)) x y))

def altered (f : D.Signal → Bool) := recolor A (action pair (D.choice f)) (D.compatible f)

end Doubles
end
end TotalColoring.Kempe

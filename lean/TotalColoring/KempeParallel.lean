import TotalColoring.KempeGraph
import TotalColoring.KempePermute

/-! Each bit partitions the palette into pairs. For each pair use
one sign per component of the graph augmented by the paired ends. -/

namespace TotalColoring.Kempe

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V C I : Type} {G : SimpleGraph V}

def Pairs (A : Classes G C) (parts : Finset (Finset V)) (pair : C ≃ I × Bool) :=
  ∀ i : I, Pairing parts (used A (pair.symm (i,false))) (used A (pair.symm (i,true)))

theorem exists_pairs (A : Classes G C) (parts : Finset (Finset V))
    (sep : ∀ S ∈ parts, ∀ T ∈ parts, S ≠ T → Disjoint S T)
    (pair : C ≃ I × Bool) : Nonempty (Pairs A parts pair) :=
  ⟨fun _ => Classical.choice (exists_pairing parts sep _ _)⟩

namespace Pairs

variable {A : Classes G C} {parts : Finset (Finset V)} {pair : C ≃ I × Bool}
    (H : Pairs A parts pair)

abbrev graph (i : I) := chains A (pair.symm (i,false)) (pair.symm (i,true)) (H i)

abbrev Signal := Σ i : I, (H.graph i).ConnectedComponent

def signal (i : I) (x : V) : H.Signal :=
  ⟨i, (H.graph i).connectedComponentMk x⟩

theorem signal_eq {i : I} {x y : V} (adj : (H.graph i).Adj x y) :
    H.signal i x = H.signal i y :=
  congrArg (Sigma.mk i) (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj adj)

def choice (f : H.Signal → Bool) (i : I) (x : V) := f (H.signal i x)

theorem compatible (f : H.Signal → Bool) : Consistent A (action pair (H.choice f)) := by
  apply action_consistent
  intro x y c edge
  apply congrArg f
  apply H.signal_eq
  rw [chains_adj]
  have eq : pair.symm ((pair c).1, (pair c).2) = c := pair.symm_apply_apply _
  cases h : (pair c).2
  · rw [h] at eq
    exact .inl (eq.symm ▸ edge : A.edge (pair.symm ((pair c).1, false)) x y)
  · rw [h] at eq
    exact .inr (.inl (eq.symm ▸ edge : A.edge (pair.symm ((pair c).1, true)) x y))

end Pairs
end
end TotalColoring.Kempe

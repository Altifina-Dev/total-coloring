import MultiDivision.Slots

/-! Simultaneous disjoint color pairs on a named multigraph.
Each signal is one component after joining path ends, including
the extra joins used to balance the two shores of a paired core. -/

namespace MultiTotal.Bits

open Finset Graph TotalColoring.Kempe
open scoped Classical
noncomputable section

variable {V E C I : Type} [Fintype V] {G : Graph V E}

def Pairs (A : G.Painting C) (F : PairedParts V) (pair : C ≃ I × Bool) :=
  ∀ i : I, Double F.parts F.blocks F.flipped
    (A.hit (pair.symm (i,false))) (A.hit (pair.symm (i,true)))

theorem exists_pairs (A : G.Painting C) (F : PairedParts V) (pair : C ≃ I × Bool) :
    Nonempty (Pairs A F pair) :=
  ⟨fun _ => Classical.choice (double_pair F.grouping _ _)⟩

namespace Pairs

variable {A : G.Painting C} {F : PairedParts V} {pair : C ≃ I × Bool}
    (H : Pairs A F pair)

abbrev graph (i : I) := A.joined (pair.symm (i,false)) (pair.symm (i,true)) (H i).outer

abbrev Signal := Σ i : I, (H.graph i).ConnectedComponent

def signal (i : I) (x : V) : H.Signal :=
  ⟨i, (H.graph i).connectedComponentMk x⟩

theorem signal_eq {i : I} {x y : V} (adj : (H.graph i).Adj x y) :
    H.signal i x = H.signal i y :=
  congrArg (Sigma.mk i) (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj adj)

def choice (f : H.Signal → Bool) (i : I) (x : V) := f (H.signal i x)

theorem compatible (f : H.Signal → Bool) : Bits.Consistent A (action pair (H.choice f)) := by
  intro x y c edge
  apply pair.injective
  rw [action_apply,action_apply]
  have line : (H.graph (pair c).1).Adj x y := by
    have eq : pair.symm ((pair c).1, (pair c).2) = c := pair.symm_apply_apply _
    cases h : (pair c).2
    · rw [h] at eq
      exact .inl (eq.symm ▸ edge : A.line (pair.symm ((pair c).1,false)) x y)
    · rw [h] at eq
      exact .inr (.inl (eq.symm ▸ edge : A.line (pair.symm ((pair c).1,true)) x y))
  unfold choice
  rw [H.signal_eq line]

def altered (f : H.Signal → Bool) := Bits.recolor A (action pair (H.choice f)) (H.compatible f)

theorem hit_altered (f : H.Signal → Bool) (i : I) (b : Bool) :
    (H.altered f).hit (pair.symm (i,b)) =
      exchange (A.hit (pair.symm (i,b))) (A.hit (pair.symm (i,!b)))
        (fun x => H.choice f i x = true) := by
  funext x
  apply propext
  rw [altered,recolor_hit]
  simp only [action, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply, exchange]
  by_cases h : H.choice f i x = true
  · rw [ite_eq_left h,h]
    cases b <;> rfl
  · rw [ite_eq_right h,Bool.eq_false_iff.mpr h]
    cases b <;> rfl

end Pairs
end
end MultiTotal.Bits

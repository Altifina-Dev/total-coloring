import TotalColoring.RoundChange
import TotalColoring.Extraction
import TotalColoring.SplitEdgeCount

/-! Stack a family of matchings on separate layers. Slicing recovers
each matching, and the loss and internal edge counts add over layers. -/

namespace TotalColoring.Round

open Finset SimpleGraph
open scoped Classical

variable {I V : Type}

def stack (M : I → SimpleGraph V) : SimpleGraph (I × V) where
  Adj x y := x.1 = y.1 ∧ (M x.1).Adj x.2 y.2
  symm.symm _ _ h := ⟨h.1.symm, by rw [← h.1]; exact h.2.symm⟩
  loopless.irrefl _ h := h.2.ne rfl

def slice (A : SimpleGraph (I × V)) (i : I) : SimpleGraph V where
  Adj x y := A.Adj (i, x) (i, y)
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h.ne rfl

theorem stack_thin (M : I → SimpleGraph V) (h : ∀ i, Thin (M i)) : Thin (stack M) := by
  intro x y z hy hz
  exact Prod.ext (hy.1.symm.trans hz.1) (h x.1 x.2 y.2 z.2 hy.2 hz.2)

theorem stack_layer (M : I → SimpleGraph V) : Layered (stack M) :=
  fun _ _ h => h.1

theorem slice_thin (A : SimpleGraph (I × V)) (h : Thin A) (i : I) : Thin (slice A i) := by
  intro x y z hy hz
  exact congrArg Prod.snd (h (i, x) (i, y) (i, z) hy hz)

theorem slice_stack (M : I → SimpleGraph V) (i : I) : slice (stack M) i = M i := by
  ext x y
  simp [slice, stack]

theorem slice_le {A B : SimpleGraph (I × V)} (sub : A ≤ B) (i : I) :
    slice A i ≤ slice B i :=
  fun _ _ h => sub h

theorem free_slice (A : SimpleGraph (I × V)) (h : Layered A) (i : I) (x : V) :
    free A (i, x) ↔ free (slice A i) x := by
  refine ⟨fun a y => a (i, y), ?_⟩
  rintro a ⟨j, y⟩ adj
  have eq : i = j := h adj
  subst j
  exact a y adj

private theorem as_sum {X : Type} (A : SimpleGraph X) (T : Finset X) :
    losses A T = ∑ x ∈ T, if free A x then (1 : ℝ) else 0 :=
  (sum_boole (free A) T).symm

variable [Fintype I]

theorem layer_losses (A : SimpleGraph (I × V)) (h : Layered A) (S : Finset V) :
    losses A (univ ×ˢ S) = ∑ i, losses (slice A i) S := by
  simp only [as_sum, sum_product, free_slice A h]

theorem layer_volume (A : SimpleGraph (I × V)) (S : Finset V) :
    volume A S = ∑ i, 2 * Split.edges (slice A i) S := by
  have row (x : V) : (∑ y ∈ S, ∑ i, bit A i x y) = ∑ i, ∑ y ∈ S, bit A i x y :=
    sum_comm
  simp_rw [volume, row]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Split.edges, ← Extraction.sum_degreeTo_self]
  apply sum_congr rfl
  intro x _
  exact sum_boole ((slice A i).Adj x) S

end TotalColoring.Round

import TotalColoring.SplitChoose
import TotalColoring.SplitOrientation
import TotalColoring.SplitScale
import TotalColoring.SplitRegular
import TotalColoring.SplitError
import TotalColoring.SplitEdgeCount

/-! Section 3. Simultaneous regularity, incidence class bounds and
small-set edge estimates for both halves of a regular graph. -/

namespace TotalColoring.Split

open Finset
open scoped Classical
noncomputable section

def Child {V I : Type} [Fintype V] [DecidableEq I]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (lab : V → V → I) (k N : ℕ) :=
  H.IsRegularOfDegree (k / 2) ∧
  (∀ x i, |(classCount H lab x i : ℝ) - (classCount G lab x i : ℝ) / 2| ≤ 1) ∧
  ∀ S : Finset V, S.card ≤ N →
    |edges H S - edges G S / 2| ≤ 2 * err k * S.card

def Divides (I : Type) [DecidableEq I] (L : ℝ) (d : ℕ) :=
  ∀ k N : ℕ, (N : ℝ) ≤ L * d → (Real.log d) ^ 5 ≤ k → k ≤ d → 4 ∣ k →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree k → ∀ lab : V → V → I,
    ∃ (H H' : SimpleGraph V) (_ : DecidableRel H.Adj) (_ : DecidableRel H'.Adj),
      G = H ⊔ H' ∧ Disjoint H H' ∧ Child G H lab k N ∧ Child G H' lab k N

theorem division (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (L : ℝ) (pos : 0 < L) :
    ∃ D : ℕ, ∀ d ≥ D, Divides I L d := by
  obtain ⟨D, ready⟩ := scale_threshold (Fintype.card I) L pos
  refine ⟨D, ?_⟩
  intro d hd' k N cap low le four V _ _ G _ reg lab
  obtain ⟨s, n, hd, one, scale, bound, big, tiny, size, rate⟩ :=
    ready d hd' k low (by exact_mod_cast le)
  have enough : 2 * Fintype.card I * N < 2 ^ n := by
    have z := mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 2 * (Fintype.card I : ℝ))
    rw [← mul_assoc] at z
    exact_mod_cast z.trans_lt size
  obtain ⟨A, h⟩ := orient G (fun x => by rw [reg x, Nat.even_iff]; omega)
  obtain ⟨eo, ei⟩ := h.even_halves reg four
  obtain ⟨l, r, apart, ends, even, recover⟩ := labels A eo ei lab
  obtain ⟨U, half, close⟩ := balanced_choice G h (fun x => (reg x).le) le hd one scale
    bound big tiny enough rate l r apart ends even
  have z := recover U half
  have z' := z.compl half.1
  refine ⟨graphOf G U, graphOf G (A \ U), inferInstance, inferInstance,
    h.graphOf_union half.1, h.graphOf_disjoint half.1,
    ⟨h.half_regular half.1 z reg, h.half_class half.1 z, ?_⟩,
    h.half_regular sdiff_subset z' reg, h.half_class sdiff_subset z', ?_⟩
  · intro S hs
    rw [h.deviation_eq half.1 S, err_fourth one scale]
    exact close S hs
  · intro S hs
    rw [h.deviation_eq (U := A \ U) sdiff_subset S, dev_flip half.1, abs_neg, err_fourth one scale]
    exact close S hs

end
end TotalColoring.Split

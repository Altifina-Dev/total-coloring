import TotalColoring.SplitLabels
import TotalColoring.SplitSubgraph

/-! A half of the labeled incidence graph halves every degree.
For any one class the two half-unit errors combine to at most one.
The complement has the same bounds. -/

namespace TotalColoring.Split

open Finset SimpleGraph

variable {V I : Type} [DecidableEq V] [DecidableEq I]
variable {A U : Finset (V × V)} {lab : V → V → I}

private theorem filtered_diff {E : Type} [DecidableEq E] (S T : Finset E)
    (p : E → Prop) [DecidablePred p] : (S \ T).filter p = S.filter p \ T.filter p := by
  ext e
  by_cases hp : p e <;> simp [hp]

private theorem diff_bounds {E : Type} [DecidableEq E] {S T : Finset E}
    (sub : T ⊆ S) (p : E → Prop) [DecidablePred p]
    (h : 2 * (T.filter p).card ≤ (S.filter p).card + 1 ∧
      (S.filter p).card ≤ 2 * (T.filter p).card + 1) :
    2 * ((S \ T).filter p).card ≤ (S.filter p).card + 1 ∧
    (S.filter p).card ≤ 2 * ((S \ T).filter p).card + 1 := by
  rw [filtered_diff, card_sdiff_of_subset (filter_subset_filter p sub)]
  omega

theorem LabelSplit.compl (z : LabelSplit A U lab) (sub : U ⊆ A) :
    LabelSplit A (A \ U) lab := by
  have out_eq (x : V) : outgoing (A \ U) x = outgoing A x \ outgoing U x :=
    filtered_diff A U (fun e => e.1 = x)
  have in_eq (x : V) : incoming (A \ U) x = incoming A x \ incoming U x :=
    filtered_diff A U (fun e => e.2 = x)
  have out_sub (x : V) : outgoing U x ⊆ outgoing A x :=
    filter_subset_filter (fun e : V × V => e.1 = x) sub
  have in_sub (x : V) : incoming U x ⊆ incoming A x :=
    filter_subset_filter (fun e : V × V => e.2 = x) sub
  constructor
  · intro x
    rw [out_eq, card_sdiff_of_subset (out_sub x)]
    have := z.out x
    omega
  · intro x
    rw [in_eq, card_sdiff_of_subset (in_sub x)]
    have := z.inc x
    omega
  · intro x i
    rw [out_eq]
    exact diff_bounds (out_sub x) (fun e => lab x e.2 = i) (z.out_class x i)
  · intro x i
    rw [in_eq]
    exact diff_bounds (in_sub x) (fun e => lab x e.1 = i) (z.in_class x i)

variable [Fintype V]

def classCount (G : SimpleGraph V) [DecidableRel G.Adj] (lab : V → V → I) (x : V) (i : I) :=
  ((G.neighborFinset x).filter fun y => lab x y = i).card

private theorem combine_bounds {a b c d : ℕ}
    (out : 2 * a ≤ b + 1 ∧ b ≤ 2 * a + 1)
    (inc : 2 * c ≤ d + 1 ∧ d ≤ 2 * c + 1) :
    |((a + c : ℕ) : ℝ) - ((b + d : ℕ) : ℝ) / 2| ≤ 1 := by
  have hi : 2 * ((a + c : ℕ) : ℝ) ≤ ((b + d : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show 2 * (a + c) ≤ b + d + 2 by omega)
  have lo : ((b + d : ℕ) : ℝ) ≤ 2 * ((a + c : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show b + d ≤ 2 * (a + c) + 2 by omega)
  rw [abs_le]
  constructor <;> linarith

namespace Orients

variable {G : SimpleGraph V} [DecidableRel G.Adj] (h : Orients G A)
    (sub : U ⊆ A) (z : LabelSplit A U lab)
include h sub z

theorem half_regular {k : ℕ} (reg : G.IsRegularOfDegree k) :
    (graphOf G U).IsRegularOfDegree (k / 2) := by
  intro x
  rw [h.graphOf_degree sub]
  have deg := (h.degrees x).trans (reg x)
  have ho := z.out x
  have hi := z.inc x
  omega

theorem half_class (x : V) (i : I) :
    |(classCount (graphOf G U) lab x i : ℝ) - (classCount G lab x i : ℝ) / 2| ≤ 1 := by
  have all_eq : G.neighborFinset x = (graphOf G A).neighborFinset x := by
    ext y
    rw [mem_neighborFinset, mem_neighborFinset, h.graphOf_adj (Subset.refl A), h.edges]
  unfold classCount
  rw [all_eq, h.graphOf_class sub, h.graphOf_class (Subset.refl A)]
  exact combine_bounds (z.out_class x i) (z.in_class x i)

end Orients
end TotalColoring.Split

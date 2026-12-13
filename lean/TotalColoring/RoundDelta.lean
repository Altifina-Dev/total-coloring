import TotalColoring.RoundStack

/-! Each layer contributes at most one edge of each matching at a
vertex. A component belongs to just one layer, and summing over all
components charges each layer exactly once. -/

namespace TotalColoring.Round

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {I V : Type} [Fintype I] (A B : SimpleGraph (I × V))

theorem delta_symm (c : (chain A B).ConnectedComponent) (x y : V) :
    delta A B c x y = delta A B c y x := by
  apply sum_congr rfl
  intro i _
  have sym : diff A B i y x = diff A B i x y := by
    unfold diff
    rw [bit_symm A i y x, bit_symm B i y x]
  rw [sym]
  by_cases z : diff A B i x y = 0
  · simp [z]
  · have eq : mark A B (i, x) = mark A B (i, y) := same_mark (diff_adj z)
    rw [eq]

variable [Fintype V]

omit [Fintype I] in
private theorem bit_row (thin : Thin A) (i : I) (x : V) :
    ∑ y, |bit A i x y| ≤ 1 := by
  let T := univ.filter fun y => A.Adj (i, x) (i, y)
  have size : T.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro y hy z hz
    exact congrArg Prod.snd (thin _ _ _ (mem_filter.mp hy).2 (mem_filter.mp hz).2)
  calc
    _ = ∑ y, if A.Adj (i, x) (i, y) then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro y _
      by_cases adj : A.Adj (i, x) (i, y) <;> simp [bit, adj]
    _ = (T.card : ℝ) := sum_boole _ _
    _ ≤ 1 := by exact_mod_cast size

private theorem delta_fiber (ha : Thin A) (hb : Thin B)
    (c : (chain A B).ConnectedComponent) (x : V) :
    ∑ y, |delta A B c x y| ≤ ∑ i, if mark A B (i, x) = c then (2 : ℝ) else 0 := by
  calc
    _ ≤ ∑ y, ∑ i, |if mark A B (i, x) = c then diff A B i x y else 0| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ y, |if mark A B (i, x) = c then diff A B i x y else 0| := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      by_cases eq : mark A B (i, x) = c
      · simp only [eq, ite_true]
        calc
          _ ≤ ∑ y, (|bit A i x y| + |bit B i x y|) := sum_le_sum fun _ _ => abs_sub _ _
          _ ≤ 2 := by
            rw [sum_add_distrib]
            linarith only [bit_row A ha i x, bit_row B hb i x]
      · simp [eq]

theorem delta_row (a : Layered A) (b : Layered B) (ha : Thin A) (hb : Thin B)
    (c : (chain A B).ConnectedComponent) (x : V) :
    ∑ y, |delta A B c x y| ≤ 2 := by
  let L := univ.filter fun i => mark A B (i, x) = c
  have one : L.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    exact mark_layer a b ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  refine (delta_fiber A B ha hb c x).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have low : (L.card : ℝ) ≤ 1 := by exact_mod_cast one
  exact mul_le_of_le_one_left (by norm_num) low

theorem delta_total [Fintype (chain A B).ConnectedComponent] (ha : Thin A) (hb : Thin B)
    (x : V) : (∑ c, ∑ y, |delta A B c x y|) ≤ 2 * (Fintype.card I : ℝ) := by
  refine (sum_le_sum (s := univ) (fun c _ => delta_fiber A B ha hb c x)).trans_eq ?_
  rw [sum_comm]
  simp [mul_comm]

end
end TotalColoring.Round

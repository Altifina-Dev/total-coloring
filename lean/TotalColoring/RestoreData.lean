import TotalColoring.SelectionLocalSource
import TotalColoring.SplitError

/-! A choice coordinate is assigned to a vertex and has a nonempty
bucket of possible neighbors. Buckets at one vertex are disjoint.
One hit per bucket gives the required number of distinct choices. -/

namespace TotalColoring.Restore

open Finset Selection
open scoped Classical
noncomputable section

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    {o : P → V} {U : P → Finset V} {q : V → ℕ} {b : ℝ}

structure Buckets (o : P → V) (U : P → Finset V) (q : V → ℕ) (b : ℝ) : Prop where
  pos : 0 < b
  size : ∀ x, (univ.filter fun i => o i = x).card = q x
  ne : ∀ i, (U i).Nonempty
  fee : ∀ i, 1 / ((U i).card : ℝ) ≤ q (o i) / b
  sep : ∀ i j, o i = o j → i ≠ j → Disjoint (U i) (U j)

def budget (q : V → ℕ) (b : ℝ) (T : Finset (V × V)) :=
  ∑ e ∈ T, (q e.1 : ℝ) / b

def issued (o : P → V) (f : P → V) := univ.image fun i => (o i, f i)

def Buckets.draw (B : Buckets o U q b) : Source P V where
  atom i x := if x ∈ U i then 1 / ((U i).card : ℝ) else 0
  nonneg _ _ := by split <;> positivity
  total i := by
    have pos := card_pos.mpr (B.ne i)
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      mul_one_div, div_self (by positivity)]

namespace Buckets

variable (B : Buckets o U q b) {f : P → V}

theorem mem (pos : 0 < B.draw.law.mass f) (i : P) : f i ∈ U i := by
  by_contra miss
  have zero : B.draw.law.mass f = 0 := by
    change (∏ j, B.draw.atom j (f j)) = 0
    exact prod_eq_zero (mem_univ i) (by simp [draw, miss])
  exact pos.ne' zero

theorem injection (pos : 0 < B.draw.law.mass f) :
    Function.Injective (fun i => (o i, f i)) := by
  intro i j eq
  by_contra ne
  have hit := B.mem pos i
  rw [show f i = f j from congrArg Prod.snd eq] at hit
  exact disjoint_left.mp (B.sep i j (congrArg Prod.fst eq) ne) hit (B.mem pos j)

theorem issued_count (pos : 0 < B.draw.law.mass f) (x : V) :
    ((issued o f).filter fun e => e.1 = x).card = q x := by
  rw [issued, filter_image, card_image_of_injective _ (B.injection pos)]
  exact B.size x

theorem test_count (pos : 0 < B.draw.law.mass f) (T : Finset (V × V)) :
    (T ∩ issued o f).card = (univ.filter fun i => (o i, f i) ∈ T).card := by
  rw [inter_comm, ← filter_mem_eq_inter, issued, filter_image,
    card_image_of_injective _ (B.injection pos)]

end Buckets

end
end TotalColoring.Restore

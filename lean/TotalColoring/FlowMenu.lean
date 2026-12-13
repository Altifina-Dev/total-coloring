import TotalColoring.FlowSimple
import TotalColoring.SelectionCovariance

/-! The variables in the transfer selection are precisely the missing
live vertices with their colors. An outcome gives the last vertex and
either the ordinary alternating path or a single direct edge. -/

namespace TotalColoring.Flow

open StoppedWalk Finset Selection
open scoped Classical
noncomputable section

abbrev Pick (V : Type) (n : ℕ) := V × Option (PairRoute V n)

variable {C V : Type} {n : ℕ}

abbrev Index (S : C → Finset V) := Σ c, ↥(S c)

def weight (f : C → V → V → ℝ) (g : C → V → V → PairRoute V n → ℝ)
    (c : C) (x : V) (a : Pick V n) :=
  match a.2 with
  | none => f c x a.1
  | some r => g c x a.1 r

variable [Fintype V] {S : C → Finset V}

structure Table (S : C → Finset V) (n : ℕ) where
  direct : C → V → V → ℝ
  long : C → V → V → PairRoute V n → ℝ
  first : ∀ c x y, 0 ≤ direct c x y
  second : ∀ c x y r, 0 ≤ long c x y r
  total : ∀ c, ∀ x ∈ S c, (∑ y, direct c x y) + (∑ y, ∑ r, long c x y r) = 1

namespace Table

variable (U : Table S n)

def law : Source (Index S) (Pick V n) where
  atom i := weight U.direct U.long i.1 i.2.val
  nonneg i a := by
    unfold weight
    split
    · exact U.first _ _ _
    exact U.second _ _ _ _
  total i := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_option, weight, sum_add_distrib]
    exact U.total i.1 i.2.val i.2.property

theorem average (i : Index S) (f : Pick V n → ℝ) :
    ∑ a, f a * U.law.atom i a =
      (∑ y, f (y,none) * U.direct i.1 i.2.val y) +
      (∑ y, ∑ r, f (y,some r) * U.long i.1 i.2.val y r) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option, law, weight, sum_add_distrib]

variable [Fintype C]

theorem total_sum (f : C → V → Pick V n → ℝ) :
    ∑ i : Index S, ∑ a, f i.1 i.2.val a * U.law.atom i a =
      ∑ c, ∑ x ∈ S c, ((∑ y, f c x (y,none) * U.direct c x y) +
        (∑ y, ∑ r, f c x (y,some r) * U.long c x y r)) := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_attach (S c) (fun x => (∑ y, f c x (y,none) * U.direct c x y) +
    (∑ y, ∑ r, f c x (y,some r) * U.long c x y r))]
  exact sum_congr rfl fun x _ => U.average ⟨c,x⟩ (f c x.val)

end Table
end
end TotalColoring.Flow

import MultiTotal.LocalLemmaUniform
import TotalColoring.SelectionLocalSource

/-!
# Independent trials after Lemma 2.5

The finite product law and its coordinate-independence theorem come from
the v66 formalization. Independence is used only to establish the required
conditional inequalities on disjoint trial sets.
-/

namespace MultiTotal.Probability

open Finset TotalColoring.Selection
open scoped Classical
noncomputable section

/-- A finite law gives a probability on the full algebra of subsets. -/
def ofLaw {Ω : Type*} (μ : Law Ω) : Probability Ω where
  event _ := True
  full := trivial
  diff _ _ := trivial
  prob A := μ.prob fun x => x ∈ A
  one := by simp [Law.prob, μ.total]
  nonneg _ := μ.prob_nonneg _
  add := by
    intro A B _ _ disj
    unfold Law.prob
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ A
    · simp [h, Set.disjoint_left.mp disj h]
    · simp [h]

variable {I P A : Type*} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq I]

/-- Simultaneous avoidance has positive probability if each event shares
coordinates with at most d other events and its probability is at most p. -/
theorem independent_trials (D : Source P A) (J : Finset I) (U : I → Finset P)
    (E : I → (P → A) → Prop) (locality : ∀ i, Depends (U i) (E i))
    {p : ℝ} {d : ℕ} (degree : ∀ i ∈ J, (Source.dependencies J U i).card ≤ d)
    (tail : ∀ i ∈ J, D.law.prob (E i) ≤ p)
    (hp : 0 ≤ p) (small : 2 * p < 1) (cost : 2 * p * d ≤ 1 / 2) :
    0 < D.law.prob (avoids E J) := by
  let F : I → Set (P → A) := fun i => {x | E i x}
  refine (ofLaw D.law).uniform F J (Source.dependencies J U)
    (fun _ _ => trivial) ?_ ?_ degree hp small cost
  · intro i _ j hj
    exact (mem_erase.mp (mem_filter.mp hj).1).symm
  · intro i hi S sub out disj pos
    have separate : ∀ j ∈ S, Disjoint (U i) (U j) := by
      intro j hj
      by_contra hn
      exact disjoint_left.mp disj hj (mem_filter.mpr
        ⟨mem_erase.mpr ⟨fun eq => out (eq ▸ hj), sub hj⟩, hn⟩)
    have pos' : 0 < D.law.prob (avoids E S) := pos
    change D.law.prob (fun x => avoids E S x ∧ E i x) / D.law.prob (avoids E S) ≤ p
    apply (div_le_iff₀ pos').mpr
    have swap : (fun x => avoids E S x ∧ E i x) = (fun x => E i x ∧ avoids E S x) :=
      funext fun _ => propext and_comm
    rw [swap, D.independent_avoids U E locality i S separate]
    exact mul_le_mul_of_nonneg_right (tail i hi) pos'.le

end
end MultiTotal.Probability

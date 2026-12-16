import MultiFixedColor.Theorem
import MultiFixedColor.Patterns
import MultiTotal.Extend

/-! The four main results of the 15 December 2026 manuscript.
The statements are the specifications from MultiTotal.Statements.
Patterns gives the exact scope of the refinement of Lemma 2.8. -/

namespace MultiTotal

theorem main_results : Theorem13 ∧ Theorem14 ∧ Theorem15 ∧ Theorem16 :=
  ⟨theorem_1_3, theorem_1_4, theorem_1_5, theorem_1_6⟩

end MultiTotal

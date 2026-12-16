import MultiTransfer.Direct

/-! A direct transfer inserting a fixed edge can start at either endpoint.
At each endpoint only the colors missed there can contribute. -/

namespace MultiTotal.Walk.SingleLaw

open Finset
open scoped Classical

variable {V E I C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C]
    {G : Graph V E} {R F : Finset E} {U : C → Finset E} {S : Finset V}
    {A B : I → Finset V} {e : V → Option I} {ε u a : ℝ}

theorem insert (h : ∀ c, SingleLaw G R F (U c) A B e ε u) (ep : 0 < ε) (up : 0 < u)
    (few : ∀ v, (((univ : Finset C).filter fun c =>
      v ∈ S ∧ ¬(G.star (U c) v).Nonempty).card : ℝ) ≤ a) (x y : V) :
    (∑ c, (direct G R F (U c) S A B e x y + direct G R F (U c) S A B e y x)) ≤
      2 * a * (4 / (ε * u)) := by
  have one (v w : V) : (∑ c, direct G R F (U c) S A B e v w) ≤ a * (4 / (ε * u)) := by
    let T := univ.filter fun c => v ∈ S ∧ ¬(G.star (U c) v).Nonempty
    have off (c : C) (hc : c ∈ univ) (no : c ∉ T) : direct G R F (U c) S A B e v w = 0 := by
      exact direct_zero fun live => no (mem_filter.mpr ⟨hc, live.1, live.2.1⟩)
    rw [← sum_subset (subset_univ T) off]
    refine (sum_le_sum fun c _ => (h c).cap ep up S v w).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (few v) (by positivity)
  rw [sum_add_distrib, two_mul, add_mul]
  exact add_le_add (one x y) (one y x)

end MultiTotal.Walk.SingleLaw

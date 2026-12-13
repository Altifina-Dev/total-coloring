import TotalColoring.DivideMix

/-! Lift the conflict graph and contact weights to two slots per
waiting vertex. The initial degree and weight costs at most double.
Choosing one slot at the end can only reduce each contact total. -/

namespace TotalColoring.Kempe

open Finset Divide

variable {W I C : Type}

def liftGraph (J : SimpleGraph W) : SimpleGraph (W × Fin 2) where
  Adj x y := J.Adj x.1 y.1
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h.ne rfl

instance liftGraphDecidable (J : SimpleGraph W) [DecidableRel J.Adj] :
    DecidableRel (liftGraph J).Adj :=
  fun x y => inferInstanceAs (Decidable (J.Adj x.1 y.1))

def liftWeight (a : I → W → ℝ) (i : I) (x : W × Fin 2) := a i x.1

variable [Fintype W] [DecidableEq C] (J : SimpleGraph W) [DecidableRel J.Adj]
    (a : I → W → ℝ)

theorem lift_start (addr : W × Fin 2 → C) {R : ℝ} (deg : ∀ x, 2 * (J.degree x : ℝ) ≤ R)
    (nn : ∀ i x, 0 ≤ a i x) (weight : ∀ i, 2 * (∑ x, a i x) ≤ R) :
    ∀ i, ∑ x, mix (liftGraph J) (liftWeight a) addr i x ≤ R := by
  rintro (x | ⟨i, c⟩)
  · change ∑ y, neighborTest (liftGraph J) addr x y ≤ R
    rw [neighborTest_total]
    refine le_trans ?_ (deg x.1)
    have sub : (cells (liftGraph J) addr).neighborFinset x ⊆
        J.neighborFinset x.1 ×ˢ (univ : Finset (Fin 2)) := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact mem_product.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy.1, mem_univ _⟩
    have count := card_le_card sub
    rw [card_product, card_univ, Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree, mul_comm] at count
    exact_mod_cast count
  · change ∑ y, paletteTest (liftWeight a) addr (i, c) y ≤ R
    calc
      _ ≤ ∑ y : W × Fin 2, a i y.1 := by
        apply sum_le_sum
        intro y _
        unfold paletteTest
        split
        · exact le_rfl
        · exact nn i y.1
      _ = 2 * ∑ x, a i x := by rw [Fintype.sum_prod_type, mul_sum]; simp
      _ ≤ _ := weight i

theorem lift_finish (color : W × Fin 2 → C) (pick : W → Fin 2)
    (nn : ∀ i x, 0 ≤ a i x) (i : I) (c : C) :
    (∑ x, if color (x, pick x) = c then a i x else 0) ≤
      ∑ y, paletteTest (liftWeight a) color (i, c) y := by
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro x _
  refine single_le_sum (f := fun b => paletteTest (liftWeight a) color (i, c) (x, b))
    ?_ (mem_univ (pick x))
  intro b _
  unfold paletteTest
  split
  · exact nn i x
  · exact le_rfl

end TotalColoring.Kempe

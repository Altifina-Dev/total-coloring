import MultiDistribution.Flip
import MultiDistribution.FlipUnion
import MultiDistribution.Rates

/-!
The first comparison in Step 2 of Lemma 14.4. Completing the high
vertices of each cell leaves a disjoint union of cells and ordinary
vertices. We compare this union first, then charge one unit in each
normalization for each exceptional high vertex.
-/

namespace MultiTotal.Distribution.Layer

open Finset
open scoped Classical

variable {V E I C : Type} [Fintype E] [DecidableEq E] [DecidableEq V]

theorem scaled_distance (G : Graph V E) (F : Finset E) {m : ℕ} (pos : 0 < m)
    (S T Z : Finset V) (changed : (T \ S) ∪ (S \ T) ⊆ Z)
    (cap : ∀ x ∈ Z, (G.star F x).card ≤ m) :
    |cut G F T/m - cut G F S/m| ≤ Z.card := by
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr pos
  rw [← sub_div,abs_div,abs_of_pos mp,div_le_iff₀ mp,mul_comm]
  exact cut_distance G F S T Z changed mp.le fun x hx => Nat.cast_le.mpr (cap x hx)

variable [Fintype I] {G : Graph V E} {P : Layer G I} {Q : Copies P C}
  {Z : Cells Q} {R : Budget Q}

theorem Comparison.coarse (h : Comparison Z R) (base : P.Base) (valid : Q.Valid)
    (fits : R.Fits) (J : Finset I) (X : Finset V) (region : Region Q J X)
    (degree : ∀ x ∈ P.M,
      |((G.star Q.H x).card:ℝ)/P.k - ((G.star Z.A x).card:ℝ)/P.D| ≤ Q.ε) :
    |cut G Q.H (Z.U J ∪ Z.Y X)/P.k - cut G Z.A (Z.U J ∪ Z.Y X)/P.D| ≤ R.change := by
  have sub : Z.Y X ⊆ X := sdiff_subset
  have reg := sub.trans region.regular
  have dis : Disjoint (Z.U J) (Z.Y X) := by
    refine disjoint_union_left.mpr ⟨(base.disjoint J).mono_right reg,disjoint_left.mpr ?_⟩
    intro x hx xy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp xy).2 (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
  have link (x) (hx : x ∈ Z.Y X) := h.links J X region x (mem_union_left _ (sub hx))
  refine (union_bound G Z.A Q.H (Z.U J) (Z.Y X) dis
    (fun x hx => degree x (reg hx)) link (h.induced J X region) (h.wall J X region)).trans ?_
  have size : ((Z.Y X).card:ℝ) ≤ P.n :=
    Nat.cast_le.mpr ((card_le_card sub).trans (Nat.le_of_add_right_le region.small))
  have nn : 0 ≤ 3*Q.ε + 2*R.l := by linarith only [valid.en,fits.ln]
  unfold Budget.change
  linarith only [mul_le_mul_of_nonneg_left size nn,
    mul_le_mul_of_nonneg_left (h.cap J X region) valid.en]

theorem Comparison.narrow (h : Comparison Z R) (base : P.Base) (valid : Q.Valid)
    (cells : Z.Valid) (fits : R.Fits) (J : Finset I) (X : Finset V) (region : Region Q J X)
    (cheap : cut G Q.H (P.reps J ∪ X)/P.k ≤ 1.02) :
    (P.μ:ℝ)*X.card < 0.001*P.D := by
  have reg := Z.exceptional_sub cells J X region.regular
  have num : ((Z.exceptional J X).card:ℝ) ≤ 6 * P.μ := by
    exact_mod_cast Z.exceptional_bound cells base J X region.regular cheap
  have current := scaled_distance G Q.H base.kp _ _ _ (Z.near J X)
    fun x hx => valid.current base x (reg hx)
  have old := scaled_distance G Z.A base.dp _ _ _ (Z.near J X)
    fun x hx => (cells.old x (reg hx)).le
  have diff := h.coarse base valid fits J X region (valid.degree_error base cells)
  by_contra! wide
  linarith only [h.dense J X region wide,fits.coarse,cheap,num,
    (abs_le.mp current).1,(abs_le.mp old).2,(abs_le.mp diff).1]

end MultiTotal.Distribution.Layer

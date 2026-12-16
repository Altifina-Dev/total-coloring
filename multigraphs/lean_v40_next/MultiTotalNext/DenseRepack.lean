import MultiTotalNext.DenseTypes

/-! The quantitative covering assertion used in both exchanges of Lemma 6.2.
The type cap and density tolerance are chosen before the graph and degree. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Extraction Overfull.V64.WidePartition
open scoped Classical
noncomputable section

theorem dense_repacking {t n N : ℕ} (ht : 0 < t) (hn : 0 < n) (hN : 0 < N)
    (α : ℕ → ℝ) (pos : ∀ j, 3 ≤ j → 0 < α j) :
    ∃ J : ℕ, 3 ≤ J ∧ ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (D : ℕ),
      0 < D → G.delta ≤ D → G.mu ≤ t → ∀ U : Finset V, U.card ≤ N*D →
      (1-β)*D*U.card ≤ 2*((G.inside U).card : ℝ) →
      ∃ Q, Packing (G.Competitor D n N J α) U Q ∧
        2*n*t*(U.card - (covered Q).card) ≤ D := by
  let M := N*t
  have mp : 0 < M := Nat.mul_pos hN ht
  let ξ (b _ρ : ℝ) (L : ℕ) := margin n α b L / M
  have xp (b ρ : ℝ) (L : ℕ) (_ : 0 < b) (_ : b ≤ 1) (_ : 0 < ρ) (_ : ρ ≤ 1)
      (h : 3 ≤ L) (_ : Odd L) : 0 < ξ b ρ L :=
    div_pos (lt_min (by positivity) (pos _ (h.trans (le_max_left _ _)))) (by positivity)
  obtain ⟨ε,ep,s,make⟩ := sparse_partition.{0,0} M mp ξ xp
  let j (i : Fin (20*M)) := typeIndex (s i).b (s i).length
  let J := max 3 (univ.sup j)
  let β := min ε (1/2)
  refine ⟨J,le_max_left _ _,β,lt_min ep (by norm_num),min_le_right _ _,?_⟩
  intro V E _ _ G D dp bound mult U sub density
  have cap : (G.cutTo U).MultiplicityLE t := by
    intro x y
    rw [G.cutTo_multiplicity]
    exact (G.bundle_le x.val y.val).trans mult
  have maxD : (G.cutTo U).maxDegree ≤ D :=
    Finset.sup_le fun x _ => (G.cutTo_bound U x).trans bound
  let A : ℝ := M*((D:ℝ)/t)
  have tp : (0:ℝ) < t := by positivity
  have mp' : (0:ℝ) < M := by positivity
  have ae : A = (N:ℝ)*D := by
    dsimp [A,M]
    rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ tp.ne']
  have order : (U.card : ℝ) ≤ A := by rw [ae]; exact_mod_cast sub
  have loss : (∑ x : U, ((D - (G.cutTo U).degree x : ℕ) : ℝ)) ≤ ε*A*D := by
    rw [G.cutTo_loss U bound]
    have βe : β ≤ ε := min_le_left _ _
    have b := mul_le_mul βe order (Nat.cast_nonneg _) ep.le
    nlinarith only [density,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg D (α := ℝ))]
  obtain ⟨i,⟨P⟩⟩ := make U (G.inside U) (G.cutTo U) t D ht dp cap maxD
    (by simpa only [Fintype.card_coe] using order) loss
  let a := margin n α (s i).b (s i).length
  have scale : (t:ℝ)*(ξ (s i).b (s i).ρ (s i).length*A) = a*D := by
    change (t:ℝ)*(a/M*(M*((D:ℝ)/t))) = a*D
    rw [← mul_assoc (a/(M:ℝ)), div_mul_cancel₀ _ mp'.ne', mul_left_comm, mul_div_cancel₀ _ tp.ne']
  have idx : j i ≤ J := (le_sup (f := j) (mem_univ i)).trans (le_max_right _ _)
  let f := Function.Embedding.subtype (fun x => x ∈ U)
  obtain ⟨Q,hQ,total⟩ := P.pack f (Y := U) (fun x => x.property)
    (G.competitor_of_cell hn U sub (show typeIndex (s i).b (s i).length ≤ J from idx) scale.le P)
  rw [Fintype.card_coe] at total
  have diff : U.card - (covered Q).card ≤ P.exceptional.card := by omega
  have ex : (t:ℝ)*P.exceptional.card ≤ a*D :=
    (mul_le_mul_of_nonneg_left P.exceptional_size tp.le).trans_eq scale
  have atMost : a ≤ 1/(2*n:ℝ) := min_le_left _ _
  have small := (le_div_iff₀ (show (0:ℝ) < 2*n by positivity)).mp atMost
  have numeric : (2:ℝ)*n*t*P.exceptional.card ≤ D := by
    nlinarith only [mul_le_mul_of_nonneg_left ex (show (0:ℝ) ≤ 2*n by positivity),
      mul_le_mul_of_nonneg_right small (Nat.cast_nonneg D (α := ℝ))]
  exact ⟨Q,hQ,(Nat.mul_le_mul_left _ diff).trans (by exact_mod_cast numeric)⟩

end
end MultiTotal.Graph

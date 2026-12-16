import TotalColoring.SlotsMatching

/-! A simultaneous choice of disjoint nonedges for Section 13.
The exchange argument in v66 replaces the random permutation. -/

namespace MultiTotal.Typed

open Finset TotalColoring TotalColoring.LargeCore
open scoped Classical
noncomputable section

def saving (K b : ℝ) := b / K^2

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {K b : ℝ} {d : ℕ}

theorem large_pairs (kp : 1 ≤ K) (bp : 0 < b) (big : 100 ≤ d)
    (low : d+2 ≤ Fintype.card V) (size : (Fintype.card V : ℝ) ≤ K*d)
    (high : 20 ≤ saving K b*d) (grow : K ≤ (saving K b/150)^3*d)
    (many : ∀ x, (1-b)*d ≤ (H.degree x : ℝ) →
      40*b*d^2 ≤ ((missingPairs H (H.neighborFinset x)).card:ℝ)) :
    ∃ M : IndependentPairs H, 4*M.t ≤ d ∧ ∀ x, (1-b)*d ≤ (H.degree x:ℝ) →
      saving K b*d ≤ ((M.common x).card:ℝ) := by
  let I := {x : V // (1-b)*d ≤ (H.degree x:ℝ)}
  let F (i : I) := missingPairs H (H.neighborFinset i.val)
  have sub (i : I) : F i ⊆ missingPairs H univ := by
    intro p hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (mem_filter.mp hp).2⟩
  have count : (Fintype.card I : ℝ) ≤ K * d :=
    (Nat.cast_le.mpr (Fintype.card_le_of_injective (fun i : I => i.val)
      Subtype.val_injective)).trans size
  have pos : 0 < K := by linarith
  have sp : 0 < saving K b := by unfold saving; positivity
  have cap : 4*((d / 4 : ℕ) : ℝ) ≤ d := by exact_mod_cast (show 4*(d/4) ≤ d by omega)
  have cap' : ((d / 4 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.div_le_self d 4
  have many' : (d:ℝ)/2 ≤ 4*((d / 4 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show d ≤ 4*(d/4)*2 by omega)
  have tail : (Fintype.card I:ℝ)*((d/4:ℕ):ℝ) ≤ (saving K b*d/150)^3 := calc
    _ ≤ K * d * d := mul_le_mul count cap' (by positivity) (by positivity)
    _ = K * (d : ℝ)^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right grow (sq_nonneg (d : ℝ))).trans_eq (by ring)
  obtain ⟨gap,fee⟩ := tail_bound high tail
  have cost (i : I) : 9*(saving K b*d)*((Fintype.card V:ℝ)^2+
      4*(Fintype.card V:ℝ)*(d/4:ℕ)) ≤ 4*((d/4:ℕ):ℝ)*(F i).card := by
    have le : 4*((d / 4 : ℕ) : ℝ) ≤ K*d := cap.trans (le_mul_of_one_le_left (by positivity) kp)
    have w : (Fintype.card V:ℝ)^2 + 4*(Fintype.card V:ℝ)*(d/4:ℕ) ≤ 2*(K*d)^2 := by
      linarith only [pow_le_pow_left₀ (by positivity) size 2,
        mul_le_mul size le (by positivity) (by positivity)]
    calc
      _ ≤ 9*(saving K b*d)*(2*(K*d)^2) := mul_le_mul_of_nonneg_left w (by positivity)
      _ = 18*b*d^3 := by unfold saving; field_simp; ring
      _ ≤ (d:ℝ)/2 * (40*b*d^2) := by linarith only [show 0 ≤ b*d^3 by positivity]
      _ ≤ _ := mul_le_mul many' (many i.val i.property) (by positivity) (by positivity)
  obtain ⟨M,ok,pack,small,cover⟩ := PairPacking.simultaneous F sub
    (by omega : 0 < d/4) gap fee (by omega) cost
  obtain ⟨P,eq,common⟩ := index_pairs H ok pack
  refine ⟨P,by omega,fun x hx => ?_⟩
  rw [common]
  exact cover ⟨x,hx⟩

end
end MultiTotal.Typed

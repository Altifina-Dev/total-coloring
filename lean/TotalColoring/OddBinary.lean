import TotalColoring.OddSampling
import TotalColoring.DivideBlock
import TotalColoring.DivideTailMoment
import TotalColoring.KempePermute

/-! A sign used twice may have opposite effects at its two ends.
Group the two contributions before using the sampling estimate. -/

namespace TotalColoring.EvenHost

open Selection Finset Divide
open scoped Classical
noncomputable section

variable {X I B : Type} [Fintype X] [Fintype B] [Fintype I] {d : ℕ} {C : ℝ}

theorem Sampling.binary (D : Sampling d C) (hC : 1 ≤ C)
    (U : I → Finset X) (size : ∀ i, (U i).card ≤ d)
    (load : ∀ x, (univ.filter fun i => x ∈ U i).card ≤ d)
    (v : X → B) (bit : X → Bool) (two : ∀ b, (univ.filter fun x => v x = b).card ≤ 2) :
    ∃ f : B → Bool, ∀ i,
      (((U i).filter fun x => f (v x) = bit x).card : ℝ) ≤ (U i).card / 2 + error d := by
  let label (x : X) := Kempe.flipBy (!(bit x))
  let w (_ : X) : ℝ := 1
  let T (i : I) := (U i).image v
  let a (i : I) (b : B) (t : Bool) :=
    if t then coeff v label w (U i) 1 b else -coeff v label w (U i) 1 b
  have small (i : I) (_ : i ∈ univ) : ((T i).card : ℝ) ≤ C * d :=
    (Nat.cast_le.mpr (card_image_le.trans (size i))).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hC)
  have uses (b) : (univ.filter fun i => b ∈ T i).card ≤ 2 * d := by
    let V := univ.filter fun x => v x = b
    let F (x) := univ.filter fun i => x ∈ U i
    have sub : (univ.filter fun i => b ∈ T i) ⊆ V.biUnion F := by
      intro i hi
      obtain ⟨x, hit, eq⟩ := mem_image.mp (mem_filter.mp hi).2
      exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, eq⟩,
        mem_filter.mpr ⟨mem_univ _, hit⟩⟩
    refine le_trans ((card_le_card sub).trans card_biUnion_le)
      ((sum_le_sum (fun x _ => load x)).trans ?_)
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right d (two b)
  have bounded (i) (_ : i ∈ univ) (b) (_ : b ∈ T i) (t) : |a i b t| ≤ 1 := by
    have le := coeff_le v label w (U i) (a := 1) zero_lt_one
      (fun _ _ => ⟨zero_le_one, le_rfl⟩) two b
    cases t <;> simpa only [a, Bool.false_eq_true, ite_false, ite_true, abs_neg] using le
  have mean (i) (_ : i ∈ univ) (b) (_ : b ∈ T i) :
      (∑ t, (fair B).atom b t * a i b t) = 0 := by
    simp [fair, bitMass, a]
    ring
  obtain ⟨f, good⟩ := D (fair B) univ T a small uses bounded mean
  refine ⟨f, fun i => ?_⟩
  have sel (x : X) : label x (f (v x)) = true ↔ f (v x) = bit x := by
    simp only [label, Kempe.flipBy, Equiv.coe_fn_mk]
    cases bit x <;> cases f (v x) <;> decide
  have eq := grouped v label w (U i) 1 f
  rw [div_one] at eq
  have up : delta v label w (U i) f ≤ error d := eq.trans_le ((abs_le.mp (good i (mem_univ i))).2)
  simp only [delta, sel, w, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at up
  linarith only [up]

end
end TotalColoring.EvenHost

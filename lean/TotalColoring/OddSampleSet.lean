import TotalColoring.OddSampling

/-! Sample a vertex subset by independent bits with the prescribed
rate. The centered sum on a test is exactly the error in its count. -/

namespace TotalColoring.EvenHost

open Selection Finset

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {C : ℝ}

theorem Sampling.sample_set (sample : Sampling d C) (hd : 1 ≤ d) (all : Finset (Finset V))
    (size : ∀ Y ∈ all, (Y.card : ℝ) ≤ C * d)
    (count : ∀ v, (all.filter fun Y => v ∈ Y).card ≤ 2 * d) :
    ∃ W : Finset V, ∀ Y ∈ all, |((W ∩ Y).card : ℝ) - Y.card * rate d| ≤ error d := by
  have nn : 0 ≤ rate d := by unfold rate; positivity
  have cap : rate d ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) (by norm_num)
  let D : Source V Bool :=
    { atom := fun _ => bitMass (rate d)
      nonneg := fun _ b => by
        cases b
        · exact sub_nonneg.mpr cap
        · exact nn
      total := fun _ => by simp [bitMass] }
  let a (_ : Finset V) (_ : V) (b : Bool) := (if b then (1 : ℝ) else 0) - rate d
  have small (Y : Finset V) (v : V) (b : Bool) : |a Y v b| ≤ 1 := by
    unfold a
    split <;> rw [abs_le] <;> constructor <;> linarith only [nn, cap]
  have centered (Y : Finset V) (v : V) : (∑ b, D.atom v b * a Y v b) = 0 := by
    simp [D, bitMass, a]
    ring
  obtain ⟨f, good⟩ := sample D all id a size count
    (fun Y _ v _ => small Y v) (fun Y _ v _ => centered Y v)
  let W := univ.filter fun v => f v
  refine ⟨W, ?_⟩
  intro Y hy
  have hits : (Y.filter fun v => f v) = W ∩ Y := by
    ext v
    simp [W, and_comm]
  have bound := good Y hy
  simp only [id_eq, a, sum_sub_distrib, sum_boole, hits, sum_const, nsmul_eq_mul] at bound
  exact bound

end TotalColoring.EvenHost

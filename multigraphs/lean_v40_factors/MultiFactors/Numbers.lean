import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Representative counts before the division in Proposition 14.3.
Keep the fixed minimum of 10000μ. The additional 1000 times the
possible imbalance already guarantees the side ratio. The same
allocation leaves room to avoid preceding neighbours and full bins. -/

namespace MultiTotal.Division

noncomputable section

def numberBound (μ D : ℕ) (b θ : ℝ) :=
  12000 * (μ:ℝ) * (2 + b/D + Real.sqrt (2*b) + b/(θ*D)) + b/D

def numberLimit (μ D : ℕ) (b θ : ℝ) :=
  2 * 10^4 * (μ:ℝ) * (2 + b/D + Real.sqrt (2*b) + b/(θ*D)) + b/D

theorem numberBound_le (μ D : ℕ) (b θ : ℝ) (tp : 0 < θ) (bn : 0 ≤ b) :
    numberBound μ D b θ ≤ numberLimit μ D b θ := by
  unfold numberBound numberLimit
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) (by positivity)) _

private theorem reserve_count (μ D : ℕ) (b θ : ℝ) (mp : 1 ≤ μ) (dp : 0 < D)
    (tp : 0 < θ) (bn : 0 ≤ b) :
    ∃ k : ℕ, 10000*μ ≤ k ∧ 1000*(b/D) ≤ (k:ℝ) ∧
      Real.sqrt (2*b) + b/(6*(θ*D)) < k ∧ 2*(k:ℝ) + b/D ≤ numberBound μ D b θ := by
  let L := b/D + Real.sqrt (2*b) + b/(θ*D)
  let t := 10000*(μ:ℝ) + 1000*L
  have one : (1:ℝ) ≤ μ := by exact_mod_cast mp
  have a : 0 ≤ b/D := by positivity
  have u := Real.sqrt_nonneg (2*b)
  have v : 0 ≤ b/(θ*D) := by positivity
  have ln : 0 ≤ L := add_nonneg (add_nonneg a u) v
  have up : b/(6*(θ*D)) ≤ b/(θ*D) :=
    div_le_div_of_nonneg_left bn (by positivity)
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have floor := Nat.le_ceil t
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ t by unfold t; positivity)
  have scaled := le_mul_of_one_le_left ln one
  unfold t L at floor ceil scaled
  refine ⟨⌈t⌉₊,?_,?_,?_,?_⟩
  · have lower : 10000*(μ:ℝ) ≤ (⌈t⌉₊:ℝ) := by linarith only [floor,a,u,v]
    exact_mod_cast lower
  · linarith only [floor,u,v,one]
  · linarith only [floor,one,a,u,v,up]
  · unfold numberBound
    linarith only [ceil,one,scaled,a,u,v]

theorem bipartite_numbers (μ D l r : ℕ) (b θ : ℝ) (mp : 1 ≤ μ) (dp : 0 < D)
    (tp : 0 < θ) (bn : 0 ≤ b) (diff : (D:ℝ)*|(l:ℝ)-r| ≤ b) :
    ∃ R S : ℕ, R+r = S+l ∧ (R+S)%2 = (l+r)%2 ∧ 10000*μ ≤ min R S ∧
      0.999 * ((max R S : ℕ):ℝ) ≤ ((min R S : ℕ):ℝ) ∧
      Real.sqrt (2*b) + b/(6*(θ*D)) < ((min R S : ℕ):ℝ) ∧
      ((R+S:ℕ):ℝ) ≤ numberBound μ D b θ := by
  obtain ⟨k,large,scale,room,cap⟩ := reserve_count μ D b θ mp dp tp bn
  let R := k + (l-r)
  let S := k + (r-l)
  have low : min R S = k := by unfold R S; omega
  have high : max R S = k + (l-r) + (r-l) := by unfold R S; omega
  have gap : ((l-r:ℕ):ℝ) + ((r-l:ℕ):ℝ) ≤ b/D := by
    rw [le_div_iff₀ (by positivity : 0 < (D:ℝ)), mul_comm]
    rcases le_total l r with h | h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_add,Nat.cast_sub h]
      rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))] at diff
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,add_zero,Nat.cast_sub h]
      rwa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))] at diff
  refine ⟨R,S,by unfold R S; omega,by unfold R S; omega,low.symm ▸ large,?_,by rwa [low],?_⟩
  · rw [low,high,Nat.cast_add,Nat.cast_add]
    linarith only [gap,scale,show 0 ≤ b/D by positivity]
  · unfold R S
    push_cast
    linarith only [gap,cap]

theorem ordinary_numbers (μ D l : ℕ) (b θ : ℝ) (mp : 1 ≤ μ) (dp : 0 < D)
    (tp : 0 < θ) (bn : 0 ≤ b) :
    ∃ R : ℕ, R%2 = l%2 ∧ 10000*μ ≤ R ∧
      Real.sqrt (2*b) + b/(6*(θ*D)) < R ∧ (R:ℝ) ≤ numberBound μ D b θ := by
  obtain ⟨k,large,_,room,cap⟩ := reserve_count μ D b θ mp dp tp bn
  obtain ⟨R,par,lo,hi⟩ : ∃ R : ℕ, R%2 = l%2 ∧ k ≤ R ∧ R ≤ 2*k := by
    by_cases h : k%2 = l%2
    · exact ⟨k,h,le_rfl,by omega⟩
    · exact ⟨k+1,by omega,by omega,by omega⟩
  refine ⟨R,par,large.trans lo,room.trans_le (Nat.cast_le.mpr lo),?_⟩
  have bound : (R:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hi
  exact bound.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ b/D)).trans cap)

end
end MultiTotal.Division

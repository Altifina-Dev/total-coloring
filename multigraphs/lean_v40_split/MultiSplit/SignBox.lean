import MultiSplit.SignStep
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Rounding in the unit interval subject to exact constraints

The predicate P holds along each allowed direction. Heavy tests
are unchanged until their remaining weight drops to the threshold.
At that point even arbitrary rounding of the free coordinates has
displacement at most the threshold.
-/

namespace MultiTotal.Division.Half

open Finset
open scoped Classical

variable {E T : Type} {k : ℝ}

private theorem light (A F : Finset E) (sub : F ⊆ A) (w x p : E → ℝ)
    (box : ∀ e ∈ F, 0 < x e ∧ x e < 1)
    (bits : ∀ e ∈ A, p e = 0 ∨ p e = 1) (fixed : ∀ e ∉ F, p e = x e)
    (low : ∑ e ∈ F, |w e| ≤ k) :
    |∑ e ∈ A, w e * (p e - x e)| ≤ k := by
  rw [← sum_subset sub (fun e _ h => by rw [fixed e h,sub_self,mul_zero])]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans low)
  intro e he
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  obtain ⟨pos,lt⟩ := box e he
  rcases bits e (sub he) with h | h <;> rw [h,abs_le] <;> constructor <;> linarith

theorem binary_round (A : Finset E) (a : T → E → ℝ) (P : (E → ℝ) → Prop) (kn : 0 ≤ k)
    (travel : ∀ F ⊆ A, F.Nonempty → ∀ x : E → ℝ,
      (∀ e ∈ F, 0 < x e ∧ x e < 1) → (∀ e ∈ A, e ∉ F → x e = 0 ∨ x e = 1) → P x →
      ∃ d : E → ℝ, (∃ e ∈ F, d e ≠ 0) ∧ (∀ e ∉ F, d e = 0) ∧
        (∀ t : ℝ, P (fun e => x e + t*d e)) ∧
        ∀ i, k < ∑ e ∈ F, |a i e| → ∑ e ∈ A, a i e * d e = 0)
    (F : Finset E) (sub : F ⊆ A) (x : E → ℝ)
    (box : ∀ e ∈ F, 0 < x e ∧ x e < 1)
    (ends : ∀ e ∈ A, e ∉ F → x e = 0 ∨ x e = 1) (valid : P x) :
    ∃ p : E → ℝ, (∀ e ∈ A, p e = 0 ∨ p e = 1) ∧ (∀ e ∉ F, p e = x e) ∧
      P p ∧ ∀ i, |∑ e ∈ A, a i e * (p e - x e)| ≤ k := by
  induction F using Finset.strongInductionOn generalizing x with
  | _ F ih =>
    by_cases live : F.Nonempty
    case neg =>
      refine ⟨x,fun e he => ends e he (fun h => live ⟨e,h⟩),fun _ _ => rfl,valid,fun _ => ?_⟩
      simpa only [sub_self,mul_zero,sum_const_zero,abs_zero] using kn
    obtain ⟨d,nz,off,keep,ker⟩ := travel F sub live x box ends valid
    have unit (u : ℝ) (h : 0 < u ∧ u < 1) : |2*u-1| < 1 := by
      rw [abs_lt]
      constructor <;> linarith only [h.1,h.2]
    obtain ⟨j,hj,jn⟩ := nz
    obtain ⟨t,fit,m,hm,newEnd⟩ := advance F (fun e => 2*x e-1) (fun e => 2*d e)
      (fun e he => unit _ (box e he)) ⟨j,hj,mul_ne_zero two_ne_zero jn⟩
    let y e := x e + t*d e
    let S := F.filter fun e => 0 < y e ∧ y e < 1
    have coord (e) : 2*x e-1 + t*(2*d e) = 2*y e-1 := by dsimp only [y]; ring
    have smaller : S ⊂ F := by
      refine ⟨filter_subset _ _,fun h => ?_⟩
      exact (unit (y m) (mem_filter.mp (h hm)).2).ne (by rw [← coord m]; exact newEnd)
    have old (e) (he : e ∉ F) : y e = x e := by simp [y,off e he]
    have frozen (e) (he : e ∈ A) (out : e ∉ S) : y e = 0 ∨ y e = 1 := by
      by_cases mem : e ∈ F
      · have b := fit e mem
        rw [coord,abs_le] at b
        by_cases pos : 0 < y e
        · have le : 1 ≤ y e := le_of_not_gt (fun h => out (mem_filter.mpr ⟨mem,pos,h⟩))
          exact .inr (by linarith only [le,b.2])
        · exact .inl (by linarith only [pos,b.1])
      · rw [old e mem]
        exact ends e he mem
    obtain ⟨p,bits,same,good,bound⟩ :=
      ih S smaller (smaller.1.trans sub) y (fun _ h => (mem_filter.mp h).2) frozen (keep t)
    have fixed (e) (he : e ∉ F) : p e = x e :=
      (same e (fun h => he (smaller.1 h))).trans (old e he)
    refine ⟨p,bits,fixed,good,fun i => ?_⟩
    by_cases heavy : k < ∑ e ∈ F, |a i e|
    · have move : (∑ e ∈ A, a i e * (p e - x e)) =
          (∑ e ∈ A, a i e * (p e - y e)) + t * (∑ e ∈ A, a i e * d e) := by
        rw [mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun e _ => ?_
        dsimp only [y]
        ring
      rw [move,ker i heavy,mul_zero,add_zero]
      exact bound i
    · exact light A F sub (a i) x p box bits fixed (le_of_not_gt heavy)

end MultiTotal.Division.Half

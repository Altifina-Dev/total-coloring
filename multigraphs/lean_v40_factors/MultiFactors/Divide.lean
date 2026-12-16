import MultiFactors.Step
import MultiFactors.Join

/-! A trimmed factor of degree 2^n k splits into exactly 2^n
factors of degree k with uniform discrepancies. At every division
the reserve and representative degrees are checked anew. -/

namespace MultiTotal.Division.Plan

open Finset
open scoped Classical

variable {V E J : Type} [DecidableEq E] [Fintype V] {G : Graph V E} {p : ℕ}
    (P : Plan G J p) {A B : Finset E} {d k N n : ℕ} {z : ℝ}

def Divisible (d k N : ℕ) (z : ℝ) :=
  ∀ s m, k ≤ s → s ≤ d → Even s → Permitted p z s m →
    ∀ B, P.Ready B s z → ∃ U, P.Good B U s m N z ∧ P.Good B (B \ U) s (s-m) N z

variable {P}

theorem Divisible.halves (split : P.Divisible d k N z)
    (old : P.Margins A d z) (zp : 0 < z) (dp : 0 < d)
    (kp : 0 < k) (even : Even k) (low : b₀ p z ≤ k)
    (room : 2 * a₁ p z ≤ z*k)
    (le : 2^n*k ≤ d) (h : P.Close A B d (2^n*k) N z) :
    ∃ F : Fin (2^n) → Finset E, (∀ i, P.Close A (F i) d k N z) ∧
      (Pairwise fun i j => Disjoint (F i) (F j)) ∧ univ.biUnion F = B := by
  induction n generalizing B with
  | zero =>
    rw [pow_zero,one_mul] at h
    refine ⟨fun _ => B, fun _ => h, ?_, ?_⟩
    · intro i j ne
      have := i.isLt
      have := j.isLt
      apply False.elim
      apply ne
      exact Fin.ext (by omega)
    · ext e
      simp only [mem_biUnion,mem_univ,true_and]
      exact ⟨fun h => h.choose_spec, fun he => ⟨⟨0,by simp⟩,he⟩⟩
  | succ n ih =>
    let m := 2^n*k
    have km : k ≤ m := Nat.le_mul_of_pos_left _ (by positivity)
    have mp : 0 < m := kp.trans_le km
    have dbl : 2^(n+1)*k = 2*m := by rw [pow_succ',mul_assoc]
    rw [dbl] at le h
    have ready := h.ready old dp (room.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by omega : k ≤ 2*m)) zp.le))
    have me : Even m := even.mul_left _
    have choice : Permitted p z (2*m) m := Or.inr (Or.inr ⟨me,by omega,by omega⟩)
    obtain ⟨U,left,right⟩ := split (2*m) m (by omega) le (even_two_mul m) choice B ready
    rw [show 2*m-m=m by omega] at right
    have md : 2^n*k ≤ d := by change m ≤ d; omega
    obtain ⟨L,hl,lp,ls⟩ := ih md (h.child mp left)
    obtain ⟨R,hr,rp,rs⟩ := ih md (h.child mp right)
    exact join_halves (fun T => P.Close A T d k N z) left.sub L R hl hr lp rp ls rs

theorem Divisible.factors (split : P.Divisible d k N z)
    (old : P.Margins A d z) (zp : 0 < z) (de : Even d)
    (kp : 0 < k) (even : Even k) (low : b₀ p z ≤ k)
    (room : 2 * a₁ p z ≤ z*k)
    (le : 2^n*k ≤ d) (trim : d ≤ 2*(2^n*k))
    (ok : Permitted p z d (2^n*k)) :
    ∃ F : Fin (2^n) → Finset E, (∀ i, P.Close A (F i) d k N z) ∧
      (Pairwise fun i j => Disjoint (F i) (F j)) ∧
      P.Good A (univ.biUnion F) d (2^n*k) N z ∧
      P.Good A (A \ univ.biUnion F) d (d-2^n*k) N z := by
  have kd : k ≤ d := le_trans (Nat.le_mul_of_pos_left k (by positivity)) le
  obtain ⟨B,h,other⟩ := split d _ kd le_rfl de ok A (old.ready zp)
  obtain ⟨F,close,pair,eq⟩ :=
    split.halves old zp (kp.trans_le kd) kp even low room le (first h zp (trim_rate trim))
  exact ⟨F,close,pair,eq.symm ▸ h,eq.symm ▸ other⟩

end MultiTotal.Division.Plan

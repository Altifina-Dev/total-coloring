import MultiSplit.SignKernel
import TotalColoring.SplitEven

/-!
# Simultaneous degree and test equations

Use a kernel vector on the free edges. If all these edges have both
endpoints constrained, the signed sum of the vertex equations vanishes.
In that case it suffices to include all but one vertex equation.
-/

namespace MultiTotal.Division.Half

open Finset TotalColoring.Split
open scoped Classical

variable {E W T : Type}

theorem joint (R : W → E → Prop) (a : T → E → ℝ)
    (F : Finset E) (Y : Finset W) (Q : Finset T) (few : Y.card + Q.card < F.card) :
    ∃ d : E → ℝ, (∃ e ∈ F, d e ≠ 0) ∧ (∀ e ∉ F, d e = 0) ∧
      (∀ x ∈ Y, ∑ e ∈ F.filter (R x), d e = 0) ∧
      ∀ i ∈ Q, ∑ e ∈ F, a i e * d e = 0 := by
  let row : ↥Y ⊕ ↥Q → E → ℝ :=
    Sum.elim (fun x e => if R x.val e then 1 else 0) (fun i => a i.val)
  let M : Matrix (↥Y ⊕ ↥Q) ↥F ℝ := Matrix.of fun i e => row i e.val
  have large : Module.finrank ℝ (↥Y ⊕ ↥Q → ℝ) < Module.finrank ℝ (↥F → ℝ) := by
    simpa only [Module.finrank_pi,Fintype.card_sum,Fintype.card_coe] using few
  obtain ⟨z,hz,nz⟩ := (Submodule.ne_bot_iff _).mp
    (M.mulVecLin.ker_ne_bot_of_finrank_lt large)
  let d e := if he : e ∈ F then z ⟨e,he⟩ else 0
  have inside (e : ↥F) : d e.val = z e := by simp [d,e.property]
  have ker (i) : ∑ e ∈ F, row i e * d e = 0 := by
    have eq : (∑ e : ↥F, row i e.val * z e) = 0 :=
      congrFun (LinearMap.mem_ker.mp hz) i
    refine (sum_attach F (fun e => row i e * d e)).symm.trans (Eq.trans ?_ eq)
    exact sum_congr rfl fun e _ => congrArg (row i e.val * ·) (inside e)
  refine ⟨d,?_,fun e he => by simp [d,he],?_,fun i hi => ker (.inr ⟨i,hi⟩)⟩
  · by_contra! zero
    exact nz (funext fun e => (inside e).symm.trans (zero e.val e.property))
  · intro x hx
    simpa only [row,Sum.elim_inl,ite_mul,one_mul,zero_mul,sum_filter]
      using ker (.inl ⟨x,hx⟩)

theorem redundant [DecidableEq W] (l r : E → W) (apart : ∀ e f, l e ≠ r f)
    (F : Finset E) (H : Finset W) (both : ∀ e ∈ F, l e ∈ H ∧ r e ∈ H)
    (m : W) (hm : m ∈ H) (d : E → ℝ)
    (rest : ∀ x ∈ H.erase m, ∑ e ∈ F.filter (incidence l r x), d e = 0) :
    ∀ x ∈ H, ∑ e ∈ F.filter (incidence l r x), d e = 0 := by
  let s (x : W) : ℝ := if ∃ e, l e = x then 1 else -1
  have total : (∑ x ∈ H, s x * ∑ e ∈ F.filter (incidence l r x), d e) = 0 := by
    simp only [sum_filter,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun e he => ?_
    have eq : H.filter (fun x => incidence l r x e) = {l e,r e} := by
      ext x
      rw [mem_filter,(incidence_ends l r apart e).2 x,mem_insert,mem_singleton]
      exact and_iff_right_of_imp fun h => h.elim
        (fun h => h.symm ▸ (both e he).1) (fun h => h.symm ▸ (both e he).2)
    have pos : s (l e) = 1 := ite_eq_left ⟨e,rfl⟩
    have neg : s (r e) = -1 := ite_eq_right (fun ⟨f,h⟩ => apart f e h)
    simp only [mul_ite,mul_zero]
    rw [← sum_filter,eq,sum_insert (by simpa using apart e e),sum_singleton,pos,neg]
    simp
  have zero : (∑ x ∈ H.erase m, s x * ∑ e ∈ F.filter (incidence l r x), d e) = 0 :=
    sum_eq_zero fun x hx => by rw [rest x hx,mul_zero]
  rw [← add_sum_erase _ _ hm,zero,add_zero] at total
  intro x hx
  by_cases same : x = m
  · subst x
    exact (mul_eq_zero.mp total).resolve_left (by unfold s; split <;> norm_num)
  · exact rest x (mem_erase.mpr ⟨same,hx⟩)

end MultiTotal.Division.Half

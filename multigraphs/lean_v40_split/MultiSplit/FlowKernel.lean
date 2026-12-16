import MultiSplit.FlowCount
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The sum of the signed incidence rows is zero. Dropping one active
row leaves a system with fewer equations than fractional arcs. -/

namespace MultiTotal.Division.Circulation

open Finset
open scoped Classical
noncomputable section

variable {I E : Type} [DecidableEq I] [Fintype I] [Fintype E]

private theorem total (s : E → I) (d : E → ℝ) :
    ∑ i, mass s d i = ∑ e, d e := by
  unfold mass
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by simp

omit [Fintype I] in
private theorem quiet (s : E → I) (F : Finset E) (d : E → ℝ)
    (off : ∀ e ∉ F, d e = 0) (i : I) (zero : (F.filter fun e => s e = i).card = 0) :
    mass s d i = 0 := by
  apply sum_eq_zero
  intro e _
  by_cases h : s e = i
  · have out : e ∉ F := fun he => (card_pos.mpr
      (show (F.filter fun e => s e = i).Nonempty from ⟨e, mem_filter.mpr ⟨he,h⟩⟩)).ne' zero
    rw [off e out, ite_self]
  · simp [h]

omit [Fintype I] in
private theorem kernel (s t : E → I) (F : Finset E) (H : Finset I) (few : H.card < F.card) :
    ∃ d : E → ℝ, (∃ e ∈ F, d e ≠ 0) ∧ (∀ e ∉ F, d e = 0) ∧
      ∀ i ∈ H, mass s d i = mass t d i := by
  let a (i : I) (e : E) := (if s e = i then (1:ℝ) else 0) - (if t e = i then 1 else 0)
  let M : Matrix ↥H ↥F ℝ := Matrix.of fun i e => a i.val e.val
  have large : Module.finrank ℝ (↥H → ℝ) < Module.finrank ℝ (↥F → ℝ) := by
    simpa only [Module.finrank_pi, Fintype.card_coe] using few
  obtain ⟨z,hz,nz⟩ := (Submodule.ne_bot_iff _).mp
    (M.mulVecLin.ker_ne_bot_of_finrank_lt large)
  let d (e : E) := if he : e ∈ F then z ⟨e,he⟩ else 0
  have inside (e : ↥F) : d e.val = z e := by simp [d, e.property]
  have outside (e : E) (he : e ∉ F) : d e = 0 := by simp [d, he]
  refine ⟨d, ?_, outside, ?_⟩
  · by_contra! zero
    exact nz (funext fun e => (inside e).symm.trans (zero e.val e.property))
  intro i hi
  have ker : (∑ e : ↥F, a i e.val * z e) = 0 :=
    congrFun (LinearMap.mem_ker.mp hz) ⟨i,hi⟩
  apply sub_eq_zero.mp
  rw [mass, mass, ← sum_sub_distrib]
  calc
    _ = ∑ e, a i e * d e := by
      refine sum_congr rfl fun e _ => ?_
      by_cases h : s e = i <;> by_cases k : t e = i <;> simp [a, h, k]
    _ = ∑ e ∈ F, a i e * d e := by
      rw [sum_subset (subset_univ F) (fun e _ he => by rw [outside e he, mul_zero])]
    _ = 0 := by
      refine (sum_attach F (fun e => a i e * d e)).symm.trans (Eq.trans ?_ ker)
      exact sum_congr rfl fun e _ => congrArg (a i e.val * ·) (inside e)

theorem circulate (s t : E → I) (F : Finset E) (live : F.Nonempty)
    (few : (active s t F).card ≤ F.card) :
    ∃ d : E → ℝ, (∃ e ∈ F, d e ≠ 0) ∧ (∀ e ∉ F, d e = 0) ∧
      ∀ i, mass s d i = mass t d i := by
  obtain ⟨e,he⟩ := live
  have mem : s e ∈ active s t F := by
    have pos := card_pos.mpr (show (F.filter fun a => s a = s e).Nonempty from
      ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩)
    exact mem_filter.mpr ⟨mem_univ _, pos.trans_le (Nat.le_add_right _ _)⟩
  obtain ⟨d,nz,off,ker⟩ := kernel s t F ((active s t F).erase (s e))
    ((card_erase_lt_of_mem mem).trans_le few)
  have rest (i : I) (ne : i ≠ s e) : mass s d i = mass t d i := by
    by_cases h : i ∈ active s t F
    · exact ker i (mem_erase.mpr ⟨ne,h⟩)
    have z : degree s t F i = 0 :=
      Nat.eq_zero_of_not_pos fun pos => h (mem_filter.mpr ⟨mem_univ _, pos⟩)
    obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp z
    exact (quiet s F d off i a).trans (quiet t F d off i b).symm
  refine ⟨d,nz,off,fun i => ?_⟩
  by_cases hi : i = s e
  · subst i
    have eq : ∑ j, (mass s d j - mass t d j) = 0 := by
      rw [sum_sub_distrib, total, total, sub_self]
    rw [sum_eq_single (s e) (fun j _ ne => sub_eq_zero.mpr (rest j ne))
      (fun h => (h (mem_univ _)).elim)] at eq
    exact sub_eq_zero.mp eq
  exact rest i hi

end
end MultiTotal.Division.Circulation

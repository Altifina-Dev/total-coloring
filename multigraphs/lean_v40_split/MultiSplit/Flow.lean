import MultiSplit.FlowKernel
import MultiSplit.SignStep
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Integral circulations in Lemma 14.2

An arc can move in the unit interval between its two allowed values.
At each step at least one moving arc reaches an endpoint. Its value
and all previously fixed values are then preserved.
-/

namespace MultiTotal.Division

open Finset
open scoped Classical
noncomputable section

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

namespace Circulation

omit [Fintype I] in
private theorem move (s : E → I) (x d : E → ℝ) (u : ℝ) (i : I) :
    mass s (fun e => x e + u * d e) i = mass s x i + u * mass s d i := by
  unfold mass
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by by_cases h : s e = i <;> simp [h]

private theorem round (s t : E → I) (x : E → ℝ) (q : E → ℕ) (F : Finset E)
    (box : ∀ e ∈ F, (q e : ℝ) < x e ∧ x e < (q e : ℝ) + 1)
    (fixed : ∀ e ∉ F, x e = q e) (balance : ∀ i, mass s x i = mass t x i) :
    ∃ f : E → ℕ, (∀ e, f e = q e ∨ (e ∈ F ∧ f e = q e + 1)) ∧
      ∀ i, mass s (fun e => f e) i = mass t (fun e => f e) i := by
  induction F using Finset.strongInductionOn generalizing x q with
  | _ F ih =>
    by_cases live : F.Nonempty
    case neg =>
      have eq : x = fun e => (q e : ℝ) := funext fun e => fixed e (fun he => live ⟨e,he⟩)
      exact ⟨q, fun _ => .inl rfl, eq ▸ balance⟩
    obtain ⟨d,nz,off,ker⟩ := circulate s t F live (active_bound s t x q F box fixed balance)
    let z (e : E) := 2 * (x e - q e) - 1
    have inside (e) (he : e ∈ F) : |z e| < 1 := by
      obtain ⟨lo,hi⟩ := box e he
      unfold z
      rw [abs_lt]
      constructor <;> linarith only [lo,hi]
    obtain ⟨u,valid,m,hm,hit⟩ := advance F z d inside nz
    let y (e : E) := x e + u / 2 * d e
    let R := F.filter fun e => (q e : ℝ) < y e ∧ y e < (q e : ℝ) + 1
    have smaller : R ⊂ F := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      obtain ⟨lo,hi⟩ := (mem_filter.mp (h hm)).2
      apply hit.not_lt
      rw [abs_lt]
      unfold y at lo hi
      unfold z
      constructor <;> linarith only [lo,hi]
    have old (e) (he : e ∉ F) : y e = q e := by simp [y, off e he, fixed e he]
    let a (e : E) := if y e = (q e : ℝ) + 1 then q e + 1 else q e
    have free (e) (he : e ∈ R) : (a e : ℝ) < y e ∧ y e < (a e : ℝ) + 1 := by
      obtain ⟨lo,hi⟩ := (mem_filter.mp he).2
      simpa [a, hi.ne] using And.intro lo hi
    have frozen (e) (he : e ∉ R) : y e = a e := by
      by_cases last : y e = (q e : ℝ) + 1
      · simp [a,last]
      rw [show a e = q e by simp [a,last]]
      by_cases mem : e ∈ F
      · obtain ⟨lo,hi⟩ := abs_le.mp (valid e mem)
        unfold z at lo hi
        have range : (q e : ℝ) ≤ y e ∧ y e ≤ (q e : ℝ) + 1 := by
          unfold y
          constructor <;> linarith only [lo,hi]
        exact (range.1.eq_or_lt.resolve_right fun lt =>
          he (mem_filter.mpr ⟨mem, lt, range.2.lt_of_ne last⟩)).symm
      exact old e mem
    have cons (i) : mass s y i = mass t y i := by
      unfold y
      rw [move, move, balance, ker]
    obtain ⟨f,hf,good⟩ := ih R smaller y a free frozen cons
    refine ⟨f, fun e => ?_, good⟩
    rcases hf e with eq | ⟨mem,eq⟩
    · rw [eq]
      unfold a
      split
      · next h =>
          refine .inr ⟨?_,rfl⟩
          by_contra outside
          linarith only [old e outside, h]
      · exact .inl rfl
    · obtain ⟨he,_,hi⟩ := mem_filter.mp mem
      exact .inr ⟨he, by simpa [a, hi.ne] using eq⟩

end Circulation

/-- An integral circulation within the floor and ceiling of each
given arc value. The endpoints need not determine the arc uniquely. -/
theorem integral (s t : E → I) (x : E → ℝ) (nn : ∀ e, 0 ≤ x e)
    (balance : ∀ i, (∑ e, if s e = i then x e else 0) = ∑ e, if t e = i then x e else 0) :
    ∃ f : E → ℕ, (∀ e, ⌊x e⌋₊ ≤ f e ∧ f e ≤ ⌈x e⌉₊) ∧
      ∀ i, (∑ e, if s e = i then f e else 0) = ∑ e, if t e = i then f e else 0 := by
  let q (e : E) := ⌊x e⌋₊
  let F := univ.filter fun e => (q e : ℝ) < x e
  have box (e) (he : e ∈ F) : (q e : ℝ) < x e ∧ x e < (q e : ℝ) + 1 :=
    ⟨(mem_filter.mp he).2, (Nat.floor_eq_iff (nn e)).mp rfl |>.2⟩
  have fixed (e) (he : e ∉ F) : x e = q e :=
    le_antisymm (le_of_not_gt fun h => he (mem_filter.mpr ⟨mem_univ _, h⟩)) (Nat.floor_le (nn e))
  obtain ⟨f,hf,cons⟩ := Circulation.round s t x q F box fixed balance
  refine ⟨f, fun e => ?_, fun i => ?_⟩
  · rcases hf e with eq | ⟨mem,eq⟩
    · rw [eq]
      exact ⟨le_rfl, Nat.floor_le_ceil _⟩
    · rw [eq]
      exact ⟨Nat.le_succ _, show q e < ⌈x e⌉₊ from
        Nat.cast_lt.mp ((box e mem).1.trans_le (Nat.le_ceil _))⟩
  · have h := cons i
    rw [Circulation.mass_nat, Circulation.mass_nat] at h
    exact Nat.cast_injective (R := ℝ) h

end
end MultiTotal.Division

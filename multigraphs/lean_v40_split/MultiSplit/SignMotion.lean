import MultiSplit.SignDegree
import MultiSplit.SignRows

/-!
# A direction preserving the vertex equations and heavy tests

Only the free edges with an endpoint outside X can contribute to
a test. They pay for fewer than half as many heavy tests. If there
are no such free edges, omit one redundant vertex equation instead.
-/

namespace MultiTotal.Division.Half

open Finset TotalColoring.Split
open scoped Classical

variable {W E T : Type} [Fintype T] {k : ℝ}

private theorem heavy_count (a : T → E → ℝ) (kn : 0 ≤ k)
    (F B : Finset E) (Q : Finset T) (sub : B ⊆ F) (live : B.Nonempty)
    (sparse : ∀ e ∈ B, ∑ i, |a i e| ≤ k)
    (zero : ∀ e ∈ F, e ∉ B → ∀ i, a i e = 0)
    (heavy : ∀ i ∈ Q, 2*k < ∑ e ∈ F, |a i e|) : 2*Q.card < B.card := by
  by_contra! h
  have some : Q.Nonempty := card_pos.mp (by have := card_pos.mpr live; omega)
  have lower : (∑ _i ∈ Q, 2*k) < ∑ i ∈ Q, ∑ e ∈ B, |a i e| := by
    refine sum_lt_sum_of_nonempty some fun i hi => ?_
    rw [sum_subset sub (fun e he off => by rw [zero e he off i,abs_zero])]
    exact heavy i hi
  rw [sum_comm] at lower
  have upper : (∑ e ∈ B, ∑ i ∈ Q, |a i e|) ≤ ∑ _e ∈ B, k := by
    refine sum_le_sum fun e he => le_trans ?_ (sparse e he)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ Q) fun _ _ _ => abs_nonneg _
  apply (lower.trans_le upper).not_ge
  simp only [sum_const,nsmul_eq_mul]
  have size : (B.card:ℝ) ≤ 2*Q.card := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right size kn]

variable [DecidableEq W] [DecidableEq E]

theorem motion (l r : E → W) (apart : ∀ e f, l e ≠ r f) (X : Finset W) (A : Finset E)
    (even : ∀ x ∈ X, Even (deg (incidence l r) A x))
    (a : T → E → ℝ) (kn : 0 ≤ k) (sparse : ∀ e ∈ A, ∑ i, |a i e| ≤ k)
    (zero : ∀ e ∈ A, l e ∈ X → r e ∈ X → ∀ i, a i e = 0)
    (F : Finset E) (sub : F ⊆ A) (live : F.Nonempty) (p : E → ℝ)
    (box : ∀ e ∈ F, 0 < p e ∧ p e < 1)
    (ends : ∀ e ∈ A, e ∉ F → p e = 0 ∨ p e = 1)
    (balance : ∀ x ∈ X,
      (∑ e ∈ A.filter (incidence l r x), p e) = (deg (incidence l r) A x:ℝ)/2) :
    ∃ d : E → ℝ, (∃ e ∈ F, d e ≠ 0) ∧ (∀ e ∉ F, d e = 0) ∧
      (∀ x ∈ X, ∑ e ∈ A.filter (incidence l r x), d e = 0) ∧
      ∀ i, 2*k < ∑ e ∈ F, |a i e| → ∑ e ∈ A, a i e * d e = 0 := by
  let R := incidence l r
  let H := active l r X F
  let B := outer l r X F
  let Q := univ.filter fun i => 2*k < ∑ e ∈ F, |a i e|
  have count : 2*H.card + B.card ≤ 2*F.card := by
    apply row_count l r X F apart
    intro x hx
    obtain ⟨mem,pos⟩ := mem_filter.mp hx
    exact two_free R A F sub p box ends x (even x mem) (balance x mem) pos
  have inside (e) (he : e ∈ F) (off : e ∉ B) : l e ∈ X ∧ r e ∈ X :=
    by_contra fun h => off (mem_filter.mpr ⟨he,h⟩)
  have plan : ∃ Y : Finset W, Y.card + Q.card < F.card ∧
      ∀ d : E → ℝ, (∀ x ∈ Y, ∑ e ∈ F.filter (R x), d e = 0) →
        ∀ x ∈ H, ∑ e ∈ F.filter (R x), d e = 0 := by
    by_cases many : B.Nonempty
    · have hq := heavy_count a kn F B Q (filter_subset _ _) many
        (fun e he => sparse e (sub (mem_filter.mp he).1))
        (fun e he off => zero e (sub he) (inside e he off).1 (inside e he off).2)
        (fun _ hi => (mem_filter.mp hi).2)
      exact ⟨H,by omega,fun _ h => h⟩
    have all (e) (he : e ∈ F) := inside e he (fun hb => many ⟨e,hb⟩)
    have none : Q = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      have mass : (∑ e ∈ F, |a i e|) = 0 :=
        sum_eq_zero fun e he => by rw [zero e (sub he) (all e he).1 (all e he).2 i,abs_zero]
      have h := (mem_filter.mp hi).2
      linarith only [mass,h,kn]
    have both (e) (he : e ∈ F) : l e ∈ H ∧ r e ∈ H :=
      ⟨mem_filter.mpr ⟨(all e he).1,card_pos.mpr ⟨e,mem_filter.mpr ⟨he,.inl rfl⟩⟩⟩,
        mem_filter.mpr ⟨(all e he).2,card_pos.mpr ⟨e,mem_filter.mpr ⟨he,.inr rfl⟩⟩⟩⟩
    obtain ⟨e,he⟩ := live
    have hm := (both e he).1
    refine ⟨H.erase (l e),?_,redundant l r apart F H both (l e) hm⟩
    rw [none,card_empty,add_zero]
    exact (card_lt_card (erase_ssubset hm)).trans_le (by omega)
  obtain ⟨Y,few,extend⟩ := plan
  obtain ⟨d,nz,fixed,rows,null⟩ := joint R a F Y Q few
  refine ⟨d,nz,fixed,?_,?_⟩
  · intro x hx
    rw [← sum_subset (filter_subset_filter (R x) sub) (fun e he off =>
      fixed e (fun h => off (mem_filter.mpr ⟨h,(mem_filter.mp he).2⟩)))]
    by_cases pos : 0 < deg R F x
    · exact extend d rows x (mem_filter.mpr ⟨hx,pos⟩)
    · have empty : F.filter (R x) = ∅ := card_eq_zero.mp (Nat.eq_zero_of_not_pos pos)
      rw [empty,sum_empty]
  · intro i hi
    rw [← sum_subset sub (fun e _ h => by rw [fixed e h,mul_zero])]
    exact null i (mem_filter.mpr ⟨mem_univ _,hi⟩)

end MultiTotal.Division.Half

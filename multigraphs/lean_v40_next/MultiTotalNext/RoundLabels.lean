import MultiTotalNext.RoundOrient
import TotalColoring.SplitLabels

/-! Split the in-copy and out-copy of each vertex according to the
incidence labels. The grouping proof of v66 SplitLabels works for each
row of named edges, so different parallel edges can carry different labels.
-/

namespace MultiTotal.Factor

open Finset TotalColoring.Split
open scoped Classical

variable {E V I : Type} [DecidableEq I]

section

variable [DecidableEq E]

private def liftSet (S U : Finset E) := univ.filter fun e : ↥S => e.val ∈ U

private theorem lift_filter {S U : Finset E} (sub : U ⊆ S) (m : ↥S → I) (k : E → I)
    (same : ∀ e, m e = k e.val) (i : I) :
    ((liftSet S U).filter fun e => m e = i).card = (U.filter fun e => k e = i).card := by
  apply card_bij (fun e _ => e.val)
  · intro e he
    obtain ⟨inU, hit⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp inU).2, (same e).symm.trans hit⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨inU, hit⟩ := mem_filter.mp he
    exact ⟨⟨e, sub inU⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, inU⟩,
      (same _).trans hit⟩, rfl⟩

private theorem full_filter {S : Finset E} (m : ↥S → I) (k : E → I)
    (same : ∀ e, m e = k e.val) (i : I) :
    (fiber m i).card = (S.filter fun e => k e = i).card := by
  have eq : liftSet S S = univ := by ext e; simp [liftSet]
  simpa only [eq, fiber] using lift_filter (Subset.refl S) m k same i

private theorem relabel [Fintype I] [Nonempty I] (S : Finset E) (lab : E → I)
    (even : Even S.card) :
    ∃ k : E → I, (∀ i, Even (S.filter fun e => k e = i).card) ∧
      ∀ U ⊆ S, (∀ i, 2 * (U.filter fun e => k e = i).card = (S.filter fun e => k e = i).card) →
        2 * U.card = S.card ∧ ∀ i,
          2 * (U.filter fun e => lab e = i).card ≤ (S.filter fun e => lab e = i).card + 1 ∧
          (S.filter fun e => lab e = i).card ≤ 2 * (U.filter fun e => lab e = i).card + 1 := by
  let old (e : ↥S) := lab e.val
  obtain ⟨m, grouped⟩ := even_group old (by rwa [Fintype.card_coe])
  let k (e : E) := if h : e ∈ S then m ⟨e, h⟩ else Classical.arbitrary I
  have same (e : ↥S) : m e = k e.val := by simp [k, e.property]
  refine ⟨k, fun i => ?_, ?_⟩
  · rw [← full_filter m k same i]
    exact grouped.even i
  · intro U sub half
    constructor
    · have total (Y : Finset E) : ∑ i, (Y.filter fun e => k e = i).card = Y.card := by
        simpa using sum_card_fiberwise_eq_card_filter Y univ k
      rw [← total U, ← total S, Finset.mul_sum]
      exact sum_congr rfl fun i _ => half i
    · have halves (i : I) : 2 * ((liftSet S U).filter fun e => m e = i).card =
          (fiber m i).card := by
        rw [lift_filter sub m k same, full_filter m k same]
        exact half i
      intro i
      have bound := grouped.split_bounds _ halves i
      rw [lift_filter sub old lab (fun _ => rfl), full_filter old lab (fun _ => rfl)] at bound
      exact bound

end

variable [DecidableEq E]

noncomputable def classCount (G : Graph V E) (lab : V → E → I) (A : Finset E) (x : V) (i : I) :=
  ((G.star A x).filter fun e => lab x e = i).card

theorem labels [Fintype I] [Nonempty I] (G : Graph V E)
    (A : Finset E) (a b : E → V) (ends : ∀ e, G.Joins e (a e) (b e))
    (eo : ∀ x, Even (row a A x).card) (ei : ∀ x, Even (row b A x).card)
    (lab : V → E → I) :
    ∃ l r : E → Bool × V × I, (∀ e f, l e ≠ r f) ∧
      (∀ e, G.Joins e (l e).2.1 (r e).2.1) ∧ EvenSet (incidence l r) A ∧
      ∀ U, Half (incidence l r) A U →
        (∀ x, 2 * (G.star U x).card = (G.star A x).card) ∧
        ∀ x i, |(classCount G lab U x i : ℝ) - (classCount G lab A x i : ℝ) / 2| ≤ 1 := by
  obtain ⟨left, hl⟩ := Classical.axiomOfChoice (fun x =>
    relabel (row a A x) (fun e => lab x e) (eo x))
  obtain ⟨right, hr⟩ := Classical.axiomOfChoice (fun x =>
    relabel (row b A x) (fun e => lab x e) (ei x))
  let l (e : E) := (false, (a e), left (a e) e)
  let r (e : E) := (true, (b e), right (b e) e)
  have out_eq (T : Finset E) (x : V) (i : I) :
      deg (incidence l r) T (false, x, i) =
        ((row a T x).filter fun e => left x e = i).card := by
    unfold deg
    apply congrArg Finset.card
    ext e
    by_cases hx : (a e) = x <;> simp [incidence, l, r, row, hx]
  have in_eq (T : Finset E) (x : V) (i : I) :
      deg (incidence l r) T (true, x, i) =
        ((row b T x).filter fun e => right x e = i).card := by
    unfold deg
    apply congrArg Finset.card
    ext e
    by_cases hx : (b e) = x <;> simp [incidence, l, r, row, hx]
  refine ⟨l, r, by simp [l, r], ends, ?_, ?_⟩
  · rintro ⟨side, x, i⟩
    cases side
    · rw [out_eq]
      exact (hl x).1 i
    · rw [in_eq]
      exact (hr x).1 i
  · intro U half
    have out_half (x : V) (i : I) :
        2 * ((row a U x).filter fun e => left x e = i).card =
            ((row a A x).filter fun e => left x e = i).card := by
      simpa only [out_eq] using half.2 (false, x, i)
    have in_half (x : V) (i : I) :
        2 * ((row b U x).filter fun e => right x e = i).card =
            ((row b A x).filter fun e => right x e = i).card := by
      simpa only [in_eq] using half.2 (true, x, i)
    have out_data (x : V) := (hl x).2 (row a U x)
      (filter_subset_filter (fun e : E => (a e) = x) half.1) (out_half x)
    have in_data (x : V) := (hr x).2 (row b U x)
      (filter_subset_filter (fun e : E => (b e) = x) half.1) (in_half x)
    constructor
    · intro x
      rw [row_add G ends U, row_add G ends A, mul_add, (out_data x).1, (in_data x).1]
    · intro x i
      have count (T : Finset E) : classCount G lab T x i =
          ((row a T x).filter fun e => lab x e = i).card +
          ((row b T x).filter fun e => lab x e = i).card := by
        obtain ⟨eq, dis⟩ := partition G ends T x
        rw [classCount, eq, filter_union, card_union_of_disjoint
          (dis.mono (filter_subset _ _) (filter_subset _ _))]
      have near : 2 * classCount G lab U x i ≤ classCount G lab A x i + 2 ∧
          classCount G lab A x i ≤ 2 * classCount G lab U x i + 2 := by
        rw [count U, count A]
        have := (out_data x).2 i
        have := (in_data x).2 i
        omega
      have lo : 2 * (classCount G lab U x i : ℝ) ≤ classCount G lab A x i + 2 :=
        by exact_mod_cast near.1
      have hi : (classCount G lab A x i : ℝ) ≤ 2 * classCount G lab U x i + 2 :=
        by exact_mod_cast near.2
      rw [abs_le]
      constructor <;> linarith only [lo, hi]

end MultiTotal.Factor

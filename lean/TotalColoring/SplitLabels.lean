import TotalColoring.SplitIncidence
import TotalColoring.SplitHalf

/-! Give each incidence an endpoint in the split graph. Each
out-copy and in-copy has even size, so the odd classes can be
paired separately at every copy. A half of the split graph gives
exact degrees and errors at most one half per original class. -/

namespace TotalColoring.Split

open Finset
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

variable [DecidableEq V]

structure LabelSplit (A U : Finset (V × V)) (lab : V → V → I) : Prop where
  out : ∀ x, 2 * (outgoing U x).card = (outgoing A x).card
  inc : ∀ x, 2 * (incoming U x).card = (incoming A x).card
  out_class : ∀ x i,
    2 * ((outgoing U x).filter fun e => lab x e.2 = i).card ≤
      ((outgoing A x).filter fun e => lab x e.2 = i).card + 1 ∧
    ((outgoing A x).filter fun e => lab x e.2 = i).card ≤
      2 * ((outgoing U x).filter fun e => lab x e.2 = i).card + 1
  in_class : ∀ x i,
    2 * ((incoming U x).filter fun e => lab x e.1 = i).card ≤
      ((incoming A x).filter fun e => lab x e.1 = i).card + 1 ∧
    ((incoming A x).filter fun e => lab x e.1 = i).card ≤
      2 * ((incoming U x).filter fun e => lab x e.1 = i).card + 1


theorem labels [Fintype I] [Nonempty I] (A : Finset (V × V))
    (eo : ∀ x, Even (outgoing A x).card) (ei : ∀ x, Even (incoming A x).card)
    (lab : V → V → I) :
    ∃ l r : V × V → Bool × V × I, (∀ e f, l e ≠ r f) ∧
      (∀ e, (l e).2.1 = e.1 ∧ (r e).2.1 = e.2) ∧ EvenSet (incidence l r) A ∧
      ∀ U, Half (incidence l r) A U → LabelSplit A U lab := by
  obtain ⟨left, hl⟩ := Classical.axiomOfChoice (fun x =>
    relabel (outgoing A x) (fun e => lab x e.2) (eo x))
  obtain ⟨right, hr⟩ := Classical.axiomOfChoice (fun x =>
    relabel (incoming A x) (fun e => lab x e.1) (ei x))
  let l (e : V × V) := (false, e.1, left e.1 e)
  let r (e : V × V) := (true, e.2, right e.2 e)
  have out_eq (T : Finset (V × V)) (x : V) (i : I) :
      deg (incidence l r) T (false, x, i) =
        ((outgoing T x).filter fun e => left x e = i).card := by
    unfold deg
    apply congrArg Finset.card
    ext e
    by_cases hx : e.1 = x <;> simp [incidence, l, r, outgoing, hx]
  have in_eq (T : Finset (V × V)) (x : V) (i : I) :
      deg (incidence l r) T (true, x, i) =
        ((incoming T x).filter fun e => right x e = i).card := by
    unfold deg
    apply congrArg Finset.card
    ext e
    by_cases hx : e.2 = x <;> simp [incidence, l, r, incoming, hx]
  refine ⟨l, r, by simp [l, r], fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨b, x, i⟩
    cases b
    · rw [out_eq]
      exact (hl x).1 i
    · rw [in_eq]
      exact (hr x).1 i
  · intro U half
    have out_half (x : V) (i : I) :
        2 * ((outgoing U x).filter fun e => left x e = i).card =
            ((outgoing A x).filter fun e => left x e = i).card := by
      simpa only [out_eq] using half.2 (false, x, i)
    have in_half (x : V) (i : I) :
        2 * ((incoming U x).filter fun e => right x e = i).card =
            ((incoming A x).filter fun e => right x e = i).card := by
      simpa only [in_eq] using half.2 (true, x, i)
    have out_data (x : V) := (hl x).2 (outgoing U x)
      (filter_subset_filter (fun e : V × V => e.1 = x) half.1) (out_half x)
    have in_data (x : V) := (hr x).2 (incoming U x)
      (filter_subset_filter (fun e : V × V => e.2 = x) half.1) (in_half x)
    exact ⟨fun x => (out_data x).1, fun x => (in_data x).1,
      fun x => (out_data x).2, fun x => (in_data x).2⟩

end TotalColoring.Split

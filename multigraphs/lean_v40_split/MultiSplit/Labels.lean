import MultiTotalNext.RoundLabels

/-!
Only the rows above X need even parts. The auxiliary incidence
labels of rows outside X never impose an equation.
-/

namespace MultiTotal.Division

open Finset Factor TotalColoring.Split
open scoped Classical
open private MultiTotal.Factor.relabel from MultiTotalNext.RoundLabels

variable {E V I : Type} [DecidableEq I] [DecidableEq E] [DecidableEq V]

noncomputable def copies [Fintype V] (I : Type) [Fintype I] (X : Finset V) :=
  univ.filter fun p : Bool × V × I => p.2.1 ∈ X

theorem labels_on [Fintype V] [Fintype I] [Nonempty I] (G : Graph V E)
    (X : Finset V) (A : Finset E) (a b : E → V) (ends : ∀ e, G.Joins e (a e) (b e))
    (eo : ∀ x ∈ X, Even (row a A x).card) (ei : ∀ x ∈ X, Even (row b A x).card)
    (lab : V → E → I) :
    ∃ l r : E → Bool × V × I, (∀ e f, l e ≠ r f) ∧
      (∀ e, G.Joins e (l e).2.1 (r e).2.1) ∧ (∀ p ∈ copies I X, Even (deg (incidence l r) A p)) ∧
      ∀ U ⊆ A, (∀ p ∈ copies I X, 2 * deg (incidence l r) U p = deg (incidence l r) A p) →
        ∀ x ∈ X, 2 * (row a U x).card = (row a A x).card ∧
          2 * (row b U x).card = (row b A x).card ∧ ∀ i, |(classCount G lab U x i : ℝ) - (classCount G lab A x i : ℝ) / 2| ≤ 1 := by
  have choose (f : E → V) (ev : ∀ x ∈ X, Even (row f A x).card) :
      ∃ g : V → E → I, ∀ x ∈ X, (∀ i, Even ((row f A x).filter fun e => g x e = i).card) ∧
        ∀ U ⊆ row f A x, (∀ i, 2 * (U.filter fun e => g x e = i).card =
            ((row f A x).filter fun e => g x e = i).card) →
          2 * U.card = (row f A x).card ∧ ∀ i,
            2 * (U.filter fun e => lab x e = i).card ≤
              ((row f A x).filter fun e => lab x e = i).card + 1 ∧
            ((row f A x).filter fun e => lab x e = i).card ≤
              2 * (U.filter fun e => lab x e = i).card + 1 := by
    suffices h : ∀ x, ∃ g : E → I, x ∈ X → (∀ i, Even ((row f A x).filter fun e => g e = i).card) ∧
        ∀ U ⊆ row f A x, (∀ i, 2 * (U.filter fun e => g e = i).card =
            ((row f A x).filter fun e => g e = i).card) →
          2 * U.card = (row f A x).card ∧ ∀ i,
            2 * (U.filter fun e => lab x e = i).card ≤
              ((row f A x).filter fun e => lab x e = i).card + 1 ∧
            ((row f A x).filter fun e => lab x e = i).card ≤
              2 * (U.filter fun e => lab x e = i).card + 1 from Classical.axiomOfChoice h
    intro x
    by_cases h : x ∈ X
    · obtain ⟨g,good⟩ := MultiTotal.Factor.relabel (row f A x) (lab x) (ev x h)
      exact ⟨g,fun _ => good⟩
    exact ⟨lab x,fun hh => (h hh).elim⟩
  obtain ⟨left,hl⟩ := choose a eo
  obtain ⟨right,hr⟩ := choose b ei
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
  · rintro ⟨side, x, i⟩ mem
    have hx : x ∈ X := (mem_filter.mp mem).2
    cases side
    · rw [out_eq]
      exact (hl x hx).1 i
    · rw [in_eq]
      exact (hr x hx).1 i
  · intro U sub half x hx
    have out_half (i : I) :
        2 * ((row a U x).filter fun e => left x e = i).card =
            ((row a A x).filter fun e => left x e = i).card := by
      simpa only [out_eq] using half (false, x, i) (mem_filter.mpr ⟨mem_univ _,hx⟩)
    have in_half (i : I) :
        2 * ((row b U x).filter fun e => right x e = i).card =
            ((row b A x).filter fun e => right x e = i).card := by
      simpa only [in_eq] using half (true, x, i) (mem_filter.mpr ⟨mem_univ _,hx⟩)
    have out_data := (hl x hx).2 (row a U x)
      (by intro e h; simp only [row,mem_filter] at h ⊢; exact ⟨sub h.1,h.2⟩) out_half
    have in_data := (hr x hx).2 (row b U x)
      (by intro e h; simp only [row,mem_filter] at h ⊢; exact ⟨sub h.1,h.2⟩) in_half
    refine ⟨out_data.1,in_data.1,?_⟩
    · intro i
      have count (T : Finset E) : classCount G lab T x i =
          ((row a T x).filter fun e => lab x e = i).card +
          ((row b T x).filter fun e => lab x e = i).card := by
        obtain ⟨eq, dis⟩ := partition G ends T x
        rw [classCount, eq, filter_union, card_union_of_disjoint
          (dis.mono (filter_subset _ _) (filter_subset _ _))]
      have near : 2 * classCount G lab U x i ≤ classCount G lab A x i + 2 ∧
          classCount G lab A x i ≤ 2 * classCount G lab U x i + 2 := by
        rw [count U, count A]
        have := out_data.2 i
        have := in_data.2 i
        omega
      have lo : 2 * (classCount G lab U x i : ℝ) ≤ classCount G lab A x i + 2 :=
        by exact_mod_cast near.1
      have hi : (classCount G lab A x i : ℝ) ≤ 2 * classCount G lab U x i + 2 :=
        by exact_mod_cast near.2
      rw [abs_le]
      constructor <;> linarith only [lo, hi]

end MultiTotal.Division

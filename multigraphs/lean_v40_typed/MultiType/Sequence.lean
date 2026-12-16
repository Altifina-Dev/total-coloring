import MultiSlot.UnusedPalette

/-! Assign disjoint cores one at a time. At each step the old coloring
is given on all vertices. Only its values outside the current core
are used in the conflict condition. -/

namespace MultiTotal.Typed

open Finset
open scoped Classical
noncomputable section

variable {V C I : Type} (H : SimpleGraph V) (S : I → Finset V)

theorem sequence (T : Finset I) (goal : I → (V → C) → (V → C) → Prop)
    (apart : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (congruent : ∀ i {f u v w : V → C}, (∀ x ∈ S i, v x = f x) →
      (∀ x ∈ S i, w x = u x) → goal i f u → goal i v w)
    (step : ∀ i ∈ T, ∀ g : V → C, ∃ f u : V → C, goal i f u ∧
      (∀ x ∈ S i, ∀ y ∈ S i, H.Adj x y → f x ≠ f y) ∧
      ∀ x ∈ S i, ∀ y ∉ S i, H.Adj x y → f x ≠ g y)
    (g w : V → C)
    (initial : ∀ x ∉ T.biUnion S, ∀ y ∉ T.biUnion S, H.Adj x y → g x ≠ g y) :
    ∃ f u : V → C, (∀ x ∉ T.biUnion S, f x = g x ∧ u x = w x) ∧
      (∀ x y, H.Adj x y → f x ≠ f y) ∧ ∀ i ∈ T, goal i f u := by
  induction T using Finset.induction_on generalizing g w with
  | empty =>
    exact ⟨g,w,fun _ _ => ⟨rfl,rfl⟩,fun x y => initial x (by simp) y (by simp),by simp⟩
  | @insert i T hi ih =>
    obtain ⟨l,r,localGoal,valid,external⟩ := step i (mem_insert_self _ _) g
    let h (x : V) := if x ∈ S i then l x else g x
    let k (x : V) := if x ∈ S i then r x else w x
    rw [biUnion_insert] at initial ⊢
    have old (x) (hx : x ∉ T.biUnion S) (y) (hy : y ∉ T.biUnion S)
        (adj : H.Adj x y) : h x ≠ h y := by
      by_cases a : x ∈ S i
      · by_cases b : y ∈ S i
        · simpa [h,a,b] using valid x a y b adj
        · simpa [h,a,b] using external x a y b adj
      · by_cases b : y ∈ S i
        · simpa [h,a,b] using Ne.symm (external y b x a adj.symm)
        · simpa [h,a,b] using initial x (by simp [a,hx]) y (by simp [b,hy]) adj
    obtain ⟨f,u,same,proper,rest⟩ := ih (fun j hj => step j (mem_insert_of_mem hj)) h k old
    refine ⟨f,u,fun x hx => ?_,proper,fun j hj => ?_⟩
    · obtain ⟨out,hx'⟩ := not_or.mp (mt mem_union.mpr hx)
      simpa [h,k,out] using same x hx'
    rcases mem_insert.mp hj with eq | past
    · subst j
      have off (x) (hx : x ∈ S i) : x ∉ T.biUnion S := by
        intro hx'
        obtain ⟨j,hj,mem⟩ := mem_biUnion.mp hx'
        exact disjoint_left.mp (apart i j (fun e => hi (e.symm ▸ hj))) hx mem
      exact congruent i (fun x hx => by simpa [h,hx] using (same x (off x hx)).1)
        (fun x hx => by simpa [k,hx] using (same x (off x hx)).2) localGoal
    exact rest j past

end
end MultiTotal.Typed

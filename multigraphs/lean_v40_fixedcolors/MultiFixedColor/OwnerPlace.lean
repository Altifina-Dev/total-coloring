import MultiFixedColor.OwnerPrice
import MultiSlot.Lift

/-! Use the restriction at scale t times the degree, but count
all neighboring classes on each original part. -/

namespace MultiTotal.FixedColor

open Owners Finset TotalColoring.Tight
open private block block_sum split_filter from TotalColoring.SlotsTightAssignment
open scoped Classical
noncomputable section

variable {I C : Type} {X : I → Type} [Fintype I] [∀ i, Fintype (X i)]
    [DecidableEq I] [∀ i, DecidableEq (X i)] [DecidableEq C]
    (R : ∀ i, X i → X i → Prop) (name : ∀ i, X i → C)
    (N : (Σ i, X i) → Finset (Σ i, X i)) {a d w t lam : ℝ} {g : ℕ}

set_option maxHeartbeats 2300000 in
theorem place (h : OwnerScale a g w t lam) (dp : 0 < d)
    (restrict : ∀ i, Restricted (R i) (t*d) g (w/t^2) (lam/t))
    (size : ∀ i, (Fintype.card (X i):ℝ) ≤ 1.06*d)
    (cap : ∀ i a, (univ.filter fun s => name i s = a).card ≤ 3*g)
    (symm : ∀ x y, y ∈ N x → x ∈ N y)
    (localBound : ∀ x, ((N x).card:ℝ) ≤ 2*a*d)
    (partBound : ∀ i, (∑ x : X i, ((N ⟨i,x⟩).card:ℝ)) ≤ 100*w*d^2) :
    ∃ f : ∀ i, Equiv.Perm (X i), (∀ i x, R i x (f i x)) ∧
      ∀ i j x y, (⟨i,x⟩ : Σ k, X k) ≠ ⟨j,y⟩ → ⟨j,y⟩ ∈ N ⟨i,x⟩ →
        name i (f i x) ≠ name j (f j y) := by
  unfold Restricted at restrict
  choose B rare ω data using restrict
  have wt (i) := owner_weights h dp (size i) (rare i) (ω i) (data i).2.1
    (data i).2.2.2.2.1 (data i).2.2.2.2.2.1
  have pos (i) (s) := ((data i).2.2.2.1 s).1
  have posd := mul_pos h.tp dp
  have est : Event.Estimates block N (fun s => name s.1 s.2)
      (fun s => ω s.1 s.2/(t*d)) (3*g) (160/lam/d) (500/(t^2*d)) := by
    refine ⟨fun s => (div_pos (pos _ _) posd).le,fun s => (wt _).1 _,?_,?_,?_,?_⟩
    · rintro ⟨i, x⟩ a
      let T := univ.filter fun s => name i s = name a.1 a.2
      apply le_trans _ (cap i (name a.1 a.2))
      apply le_trans _ (card_image_le (f := Sigma.mk (β := X) i) (s := T))
      apply card_le_card
      intro b hb
      obtain ⟨mem, eq⟩ := split_filter hb
      obtain ⟨s, hs, rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨s, mem_filter.mpr ⟨hs, eq⟩, rfl⟩
    · rintro ⟨i,x⟩
      rw [block_sum]
      exact (wt i).2
    · exact fun x => class_cost h dp (localBound x)
    · rintro ⟨i,x⟩
      rw [block_sum]
      exact slot_cost h dp (partBound i)
  let Y := Σ i, X i
  let mk (t : Y × Y × Y × Y) : Event Y := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  let _ : Fintype (Event Y) := Fintype.ofSurjective mk
    (fun e => ⟨(e.x, e.y, e.s, e.t), rfl⟩)
  let legal := Event.Legal block N (fun s => name s.1 s.2)
  let T := univ.filter fun e : Event Y => e.x ≠ e.y ∧ legal e
  have light := est.light T (fun _ h => (mem_filter.mp h).2.2)
  obtain ⟨f,ok,clean⟩ := Owners.simultaneous B ω posd (fun i => (data i).2.2.2.1)
    (fun i => (data i).2.2.1) (fun i => (data i).2.2.2.2.2.2) T
    (fun _ h => (mem_filter.mp h).2.1) light
  refine ⟨f,fun i x => (data i).1 _ _ (ok i x),?_⟩
  intro i j x y apart adj eq
  have inside (k : I) (u v : X k) : (⟨k, u⟩ : Y) ∈ block (X := X) ⟨k, v⟩ :=
    mem_image.mpr ⟨u, mem_univ _, rfl⟩
  let e : Event Y := ⟨⟨i, x⟩, ⟨j, y⟩, ⟨i, f i x⟩, ⟨j, f j y⟩⟩
  exact clean e (mem_filter.mpr ⟨mem_univ _, apart, adj, symm _ _ adj, inside _ _ _,
    inside _ _ _, inside _ _ _, inside _ _ _, eq⟩) ⟨rfl, rfl⟩

end
end MultiTotal.FixedColor

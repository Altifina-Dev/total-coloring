import MultiDistribution.FlipCut

/-!
Grouping vertices preserves each retained edge name. At a singleton
fiber it also preserves the star, including its counts into any set
of target vertices.
-/

namespace MultiTotal.Graph

open Finset
open scoped Classical

variable {V U E : Type} (G : Graph V E) (A : Finset E) (f : V → U)
    (good : ∀ e ∈ A, f (G.a e) ≠ f (G.b e))

def push : Graph U ↥A where
  a e := f (G.a e.val)
  b e := f (G.b e.val)
  ne e := good e.val e.property

theorem push_deg [Fintype V] [DecidableEq U] (y : U) :
    (G.push A f good).deg y =
      ∑ x ∈ univ.filter (fun x => f x = y), (G.star A x).card := by
  have eq := (G.push A f good).sum_inc univ {y}
  rw [sum_singleton] at eq
  have fiber := (G.spanning A).sum_inc univ (univ.filter fun x => f x = y)
  have size (x : V) : ((G.spanning A).star univ x).card = (G.star A x).card :=
    G.spanning_deg A x
  simp_rw [size] at fiber
  rw [deg, eq, fiber]
  simp [push, spanning]

variable {x y : V} (hx : ∀ z, f z = f x → z = x)

include hx in
theorem push_inc_iff (e : ↥A) :
    (G.push A f good).Inc (f x) e ↔ G.Inc x e.val := by
  have eq (z : V) : f z = f x ↔ z = x := ⟨hx z, congrArg f⟩
  simp only [Inc, push, eq]

include hx in
theorem push_other (e : ↥A) :
    (G.push A f good).other (f x) e = f (G.other x e.val) := by
  by_cases a : G.a e.val = x
  · simp [other, push, a]
  · have ne : f (G.a e.val) ≠ f x := fun h => a (hx _ h)
    simp [other, push, ne, a]

include hx in
theorem push_deg_at :
    (G.push A f good).deg (f x) = (G.star A x).card := by
  apply card_bij (fun e _ => e.val)
  · intro e he
    exact G.mem_star.mpr ⟨e.property, (G.push_inc_iff A f good hx e).mp
      (((G.push A f good).mem_star.mp he).2)⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro e he
    obtain ⟨ha, hit⟩ := G.mem_star.mp he
    exact ⟨⟨e, ha⟩, (G.push A f good).mem_star.mpr
      ⟨mem_univ _, (G.push_inc_iff A f good hx _).mpr hit⟩, rfl⟩

include hx in
theorem push_bundle_le [Fintype V] [Fintype E] (hy : ∀ z, f z = f y → z = y) :
    ((G.push A f good).bundle (f x) (f y)).card ≤ G.mu := by
  refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
    (G.bundle_le x y)
  intro e he
  obtain ⟨_, ne, a, b⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_univ _, fun h => ne (congrArg f h),
    (G.push_inc_iff A f good hx e).mp a, (G.push_inc_iff A f good hy e).mp b⟩

include hx in
theorem push_links (S : Finset U) :
    Distribution.links (G.push A f good) univ (f x) S =
      (((G.star A x).filter fun e => f (G.other x e) ∈ S).card : ℝ) := by
  rw [Distribution.links_star]
  apply congrArg Nat.cast
  apply card_bij (fun e _ => e.val)
  · intro e he
    obtain ⟨hs, mem⟩ := mem_filter.mp he
    rw [G.push_other A f good hx] at mem
    exact mem_filter.mpr ⟨G.mem_star.mpr ⟨e.property, (G.push_inc_iff A f good hx e).mp
      (((G.push A f good).mem_star.mp hs).2)⟩, mem⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro e he
    obtain ⟨hs, mem⟩ := mem_filter.mp he
    obtain ⟨ha, hit⟩ := G.mem_star.mp hs
    refine ⟨⟨e, ha⟩, mem_filter.mpr ⟨(G.push A f good).mem_star.mpr
      ⟨mem_univ _, (G.push_inc_iff A f good hx _).mpr hit⟩, ?_⟩, rfl⟩
    rw [G.push_other A f good hx]
    exact mem

end MultiTotal.Graph

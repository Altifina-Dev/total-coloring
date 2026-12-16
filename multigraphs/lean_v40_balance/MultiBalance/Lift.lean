import MultiTotal.Balance
import TotalColoring.SpreadBounds

/-! Transporting vertex tests to a simple graph. Only the image of
the original vertex set participates in the tests or the grouping. -/

namespace MultiTotal.Graph.Transport

open Finset TotalColoring.Kempe TotalColoring.Oriented.System
open scoped Classical
noncomputable section

variable {V W E : Type} (u : V ↪ W)

def push (T : Finset (Finset V)) := T.image fun S => S.map u

def change (flip : V → Prop) (y : W) := ∃ x, u x = y ∧ flip x

theorem flip_at (flip : V → Prop) (x : V) : change u flip (u x) ↔ flip x := by
  simp [change, u.injective.eq_iff]

theorem apart {T : Finset (Finset V)}
    (dis : ∀ S ∈ T, ∀ R ∈ T, S ≠ R → Disjoint S R) :
    ∀ S ∈ push u T, ∀ R ∈ push u T, S ≠ R → Disjoint S R := by
  intro X hx Y hy
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨R,hr,rfl⟩ := mem_image.mp hy
  intro ne
  refine disjoint_left.mpr ?_
  intro y hS hR
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hS
  have hr' : x ∈ R := by simpa using hR
  exact disjoint_left.mp (dis S hs R hr fun e => ne (congrArg (Finset.map u) e)) hx hr'

theorem group {fine coarse : Finset (Finset V)} {flip : V → Prop}
    (grp : Grouping fine coarse flip) :
    Grouping (push u fine) (push u coarse) (change u flip) := by
  refine ⟨apart u grp.parts,apart u grp.cores,?_,?_⟩
  · intro X hx
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨T,ht,sub⟩ := grp.inside S hs
    exact ⟨T.map u,mem_image.mpr ⟨T,ht,rfl⟩,map_subset_map.mpr sub⟩
  · intro X hx a ha b hb
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    rw [flip_at,flip_at]
    exact grp.same S hs x hx y hy

theorem apart_from {U : Finset V} {T : Finset (Finset V)}
    (out : ∀ x ∈ U, ∀ S ∈ T, x ∉ S) :
    ∀ x ∈ U.map u, ∀ S ∈ push u T, x ∉ S := by
  intro x hx X hX
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hX
  simpa only [mem_map', not_false_eq_true] using out a ha S hs

theorem sparse {T : Finset (Finset V)} {b : ℕ}
    (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ b) (y : W) :
    ((push u T).filter fun S => y ∈ S).card ≤ b := by
  by_cases h : ∃ x, u x = y
  · obtain ⟨x,rfl⟩ := h
    refine le_trans ?_ (few x)
    refine le_trans (card_le_card ?_) (card_image_le (f := fun S : Finset V => S.map u))
    intro X hx
    obtain ⟨hX,hy⟩ := mem_filter.mp hx
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hX
    exact mem_image.mpr ⟨S,mem_filter.mpr ⟨hs,by simpa using hy⟩,rfl⟩
  · have eq : ((push u T).filter fun S => y ∈ S) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro X hx
      obtain ⟨hX,hy⟩ := mem_filter.mp hx
      obtain ⟨S,_,rfl⟩ := mem_image.mp hX
      obtain ⟨x,_,e⟩ := mem_map.mp hy
      exact h ⟨x,e⟩
    rw [eq,card_empty]
    exact Nat.zero_le _

variable {G : Graph V E} {K : SimpleGraph W} {C : Type} {A : G.Painting C}
    {B : Classes K C}

theorem filtered (S : Finset V) (P : V → Prop) (Q : W → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ x, Q (u x) ↔ P x) :
    (S.map u).filter Q = (S.filter P).map u := by
  rw [filter_map]
  exact congrArg (Finset.map u) (filter_congr fun x _ => h x)

theorem pull {fine coarse : Finset (Finset V)} {flip : V → Prop}
    (link : ∀ i x, ¬B.free i (u x) ↔ A.hit i x)
    (sm : Smooth B (push u fine) (push u coarse) (change u flip)) :
    A.Evenly fine coarse flip := by
  have eq (i x) : used B i (u x) ↔ A.hit i x := (used_iff_not_free B i _).trans (link i x)
  have plain (i : C) (S : Finset V) : count B (S.map u) i = A.coverage S i := by
    unfold count Painting.coverage
    rw [filtered u S _ _ (eq i),card_map]
  have sg (i : C) (x : V) :
      signed (change u flip) (used B i) (u x) ↔ signed flip (A.hit i) x := by
    simp only [signed, flip_at, eq]
  have level (i : C) (S : Finset V) :
      score B (change u flip) (S.map u) i = A.level flip S i := by
    unfold score Painting.level
    rw [filtered u S _ _ (sg i),card_map]
  constructor
  · intro S hs i j
    rw [← plain,← plain]
    exact sm.1 _ (mem_image.mpr ⟨S,hs,rfl⟩) i j
  · intro S hs i j
    rw [← level,← level]
    exact sm.2 _ (mem_image.mpr ⟨S,hs,rfl⟩) i j

end
end MultiTotal.Graph.Transport

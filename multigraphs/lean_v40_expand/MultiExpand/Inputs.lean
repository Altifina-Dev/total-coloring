import MultiEarly.Scale
import MultiHolder.MenuHost
import MultiBalance.Weights

/-! Proposition 14.7. On the live set, compression preserves the
number of misses in each color. A reserve neighborhood needs one
test. The menu may use two tests to cover the live part of a set. -/

namespace MultiTotal.Expand

open Finset Walk
open scoped Classical
noncomputable section

variable {V E I : Type} [DecidableEq V] {G : Graph V E} {R : Finset E}
    {r d : ℕ} {U : Fin r → Finset E} {A B : I → Finset V} {S : Finset V}
    {u η : ℝ} {W : Finset (Finset V)}

theorem path_inputs [Fintype V] [Fintype E] [DecidableEq E]
    (zones : Zones A B S) (hm : ∀ c, G.Matching (U c))
    (left : ∀ c i, hits G (U c) (A i) ≤ η*d)
    (right : ∀ c i, hits G (U c) (B i) ≤ η*d)
    (gap : ∀ i, (B i).Nonempty → ∀ c, |discrepancy G (U c) (A i) (B i)| ≤ 2)
    (near : ∀ x, ∃ Z : Finset V, (∀ y ∈ S, (R ∩ G.bundle x y).Nonempty → y ∈ Z) ∧
      ∀ c, ((misses G U S c ∩ Z).card:ℝ) ≤ Shortcut.neighborsCost d) :
    Shortcut.PathInputs G U R A B S u η d (Shortcut.neighborsCost d) := by
  refine ⟨hm,?_,fun c i pair => Shortcut.signed_gap G (U c) (hm c) _ _ (gap i pair c),?_⟩
  · intro c i
    have sum : hits G (U c) (A i ∪ B i) = hits G (U c) (A i) + hits G (U c) (B i) := by
      unfold hits
      rw [filter_union,card_union_of_disjoint
        ((zones.ab i).mono (filter_subset _ _) (filter_subset _ _)),Nat.cast_add]
    rw [sum]
    linarith only [left c i,right c i]
  · intro c x
    obtain ⟨Z,cover,size⟩ := near x
    refine ⟨_,size c,?_⟩
    intro y bad out
    have live : y ∈ S := by_contra fun h => bad fun hy => (h hy).elim
    have miss : y ∈ misses G U S c := mem_filter.mpr ⟨live,fun h => bad fun _ => h⟩
    have empty : R ∩ G.bundle x y = ∅ :=
      not_nonempty_iff_eq_empty.mp fun h => out (mem_inter.mpr ⟨miss,cover y live h⟩)
    rw [actual_apply,empty,card_empty,Nat.cast_zero,zero_div]

variable {W₀ D : Type} [DecidableEq W₀] {M : Graph W₀ D} {Y : M.Painting (Fin r)}
    {f : V → W₀} {tests : Finset (Finset W₀)} {w : W₀ → W₀ → ℝ}
    (inj : Set.InjOn f (↑S : Set V))
    (hit : ∀ c, ∀ x ∈ S, (G.star (U c) x).Nonempty ↔ Y.hit c (f x))
    (good : Y.Distributed (S.image f) w tests d)

include inj hit in
theorem misses_count (c : Fin r) (Z : Finset V) :
    (misses G U S c ∩ Z).card =
      (((Z ∩ S).image f).filter fun y => ¬Y.hit c y).card := by
  have eq : ((Z ∩ S).image f).filter (fun y => ¬Y.hit c y) =
      (misses G U S c ∩ Z).image f := by
    ext y
    constructor
    · intro hy
      obtain ⟨mem,miss⟩ := mem_filter.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
      obtain ⟨hz,hs⟩ := mem_inter.mp hx
      exact mem_image.mpr ⟨x,mem_inter.mpr
        ⟨mem_filter.mpr ⟨hs,mt (hit c x hs).mp miss⟩,hz⟩,rfl⟩
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨mem,hz⟩ := mem_inter.mp hx
      obtain ⟨hs,miss⟩ := mem_filter.mp mem
      exact mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_inter.mpr ⟨hz,hs⟩,rfl⟩,
        mt (hit c x hs).mpr miss⟩
  rw [eq]
  exact (card_image_of_injOn fun _ hx _ hy =>
    inj (mem_filter.mp (mem_inter.mp hx).1).1 (mem_filter.mp (mem_inter.mp hy).1).1).symm

include good in
omit [DecidableEq V] in
private theorem size_empty (c : Fin r) (X : Finset W₀) (hx : X ∈ insert ∅ tests) :
    ((X.filter fun y => ¬Y.hit c y).card:ℝ) ≤ Shortcut.neighborsCost d := by
  rcases mem_insert.mp hx with rfl | h
  · rw [filter_empty,card_empty,Nat.cast_zero,Shortcut.neighborsCost]
    positivity
  exact good.size c X h

include inj hit good

theorem blocked_one_empty {Z : Finset V}
    (cover : ∃ X ∈ insert ∅ tests, (Z ∩ S).image f ⊆ X) (c : Fin r) :
    ((misses G U S c ∩ Z).card:ℝ) ≤ Shortcut.neighborsCost d := by
  obtain ⟨X,hX,sub⟩ := cover
  rw [misses_count inj hit]
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans
    (size_empty good c X hX)

theorem blocked_one {Z : Finset V}
    (cover : ∃ X ∈ tests, (Z ∩ S).image f ⊆ X) (c : Fin r) :
    ((misses G U S c ∩ Z).card:ℝ) ≤ Shortcut.neighborsCost d := by
  obtain ⟨X,hX,sub⟩ := cover
  exact blocked_one_empty inj hit good ⟨X,mem_insert_of_mem hX,sub⟩ c

theorem blocked_empty
    (cover : ∀ Z ∈ W, ∃ X ∈ insert ∅ tests, ∃ X' ∈ insert ∅ tests,
      (Z ∩ S).image f ⊆ X ∪ X') :
    ∀ c, ∀ Z ∈ W, ((misses G U S c ∩ Z).card:ℝ) ≤ Stage.menuMiss d := by
  intro c Z hZ
  obtain ⟨X,hX,X',hX',sub⟩ := cover Z hZ
  rw [misses_count inj hit]
  refine le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))) ?_
  rw [filter_union,Stage.menuMiss,two_mul]
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (size_empty good c X hX) (size_empty good c X' hX')

theorem blocked
    (cover : ∀ Z ∈ W, ∃ X ∈ tests, ∃ X' ∈ tests, (Z ∩ S).image f ⊆ X ∪ X') :
    ∀ c, ∀ Z ∈ W, ((misses G U S c ∩ Z).card:ℝ) ≤ Stage.menuMiss d := by
  refine blocked_empty inj hit good ?_
  intro Z hZ
  obtain ⟨X,hX,X',hX',sub⟩ := cover Z hZ
  exact ⟨X,mem_insert_of_mem hX,X',mem_insert_of_mem hX',sub⟩

theorem near_of_tests [Fintype E] [DecidableEq E]
    (cover : ∀ x, ∃ X ∈ insert ∅ tests,
      ∀ y ∈ S, (R ∩ G.bundle x y).Nonempty → f y ∈ X) :
    ∀ x, ∃ Z : Finset V, (∀ y ∈ S, (R ∩ G.bundle x y).Nonempty → y ∈ Z) ∧
      ∀ c, ((misses G U S c ∩ Z).card:ℝ) ≤ Shortcut.neighborsCost d := by
  intro x
  obtain ⟨X,hX,sub⟩ := cover x
  refine ⟨S.filter fun y => f y ∈ X,fun y hy h => mem_filter.mpr ⟨hy,sub y hy h⟩,
    blocked_one_empty inj hit good ⟨X,hX,?_⟩⟩
  intro y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact (mem_filter.mp (mem_inter.mp hv).1).2

end
end MultiTotal.Expand

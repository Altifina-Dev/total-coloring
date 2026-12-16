import MultiRestore.Room

/-! The forbidden support contains all original names, even after
their removal. Its degree pays only for earlier insertions in addition
to the original degree. -/

namespace MultiTotal.Switch

open Finset Division Division.Frame
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {T : Frame P C}
    {A W : Finset E} {g j : ℕ} {b η e a : ℝ}

theorem current_cap (tr : T.Track A g j b e) (gr : T.Ground j b η)
    (tol : e ≤ T.ε) (gp : 0 < g) (gd : g ≤ T.D) {B : Finset E} (sub : B ⊆ A)
    (x : V) : (G.star B x).card ≤ T.D := by
  refine (card_le_card (filter_subset_filter (G.Inc x) sub)).trans ?_
  by_cases hx : x ∈ P.X ∪ P.W
  · exact (tr.regular x (mem_union.mp hx)).trans_le gd
  · have bound := Restore.rep A (Subset.refl A) tr gr tol gp x hx
    rw [inter_self] at bound
    exact Nat.cast_le (α := ℝ) |>.mp (bound.trans ((mul_le_of_le_one_left
      (Nat.cast_nonneg g) (by norm_num : (0.005:ℝ) ≤ 1)).trans (Nat.cast_le.mpr gd)))

theorem issued_cap (gr : T.Ground j b η) (ad : a ≤ T.D)
    (past : ∀ x, ((G.star (W \ T.A) x).card:ℝ) ≤ a) (x : V) :
    (G.star W x).card ≤ 2*T.D := by
  have cap : (G.star T.A x).card ≤ T.D := by
    by_cases hx : x ∈ P.X ∪ P.W
    · exact (gr.regular x hx).le
    · have h := gr.rep x (fun h => hx (mem_union_left _ h))
        (fun h => hx (mem_union_right _ h))
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [← div_le_one (Nat.cast_pos.mpr gr.dp)]
      linarith only [h.trans (min_le_left _ _),gr.en]
  have sub : G.star W x ⊆ G.star T.A x ∪ G.star (W \ T.A) x := by
    intro f hf
    obtain ⟨hit,inc⟩ := G.mem_star.mp hf
    by_cases h : f ∈ T.A
    · exact mem_union_left _ (G.mem_star.mpr ⟨h,inc⟩)
    · exact mem_union_right _ (G.mem_star.mpr ⟨mem_sdiff.mpr ⟨hit,h⟩,inc⟩)
  rw [two_mul]
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add cap (Nat.cast_le (α := ℝ) |>.mp ((past x).trans ad)))

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem earlier (cover : A ⊆ W) (past : ∀ x, ((G.star (W \ T.A) x).card:ℝ) ≤ a)
    (x : V) : ((G.star (A \ T.A) x).card:ℝ) ≤ a :=
  le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
    (sdiff_subset_sdiff cover (Subset.refl _))))) (past x)

end
end MultiTotal.Switch

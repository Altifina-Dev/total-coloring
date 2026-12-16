import MultiEarly.Theorem
import MultiExpand.Lift

/-! A painting of the expanded names for a matching family.
Only the values at live vertices enter the weighted tests. -/

namespace MultiTotal.Expand

open Finset Graph Walk TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E W F I : Type} [DecidableEq V] [DecidableEq W] [DecidableEq E]
    {G : Graph V E} {H : Graph W F} {S : Finset V} {f : V → W} {r : ℕ}
    {U : Fin r → Finset E}

def colors (U : Fin r → Finset E) := univ.biUnion U

omit [DecidableEq V] in
theorem painting (hm : ∀ i, G.Matching (U i))
    (dis : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ Y : (G.spanning (colors U)).Painting (Fin r),
      ∀ c v, (G.star (U c) v).Nonempty ↔ Y.hit c v := by
  obtain ⟨Y,eq⟩ := paint_subset (S := colors U) hm dis
    (fun e he => let ⟨c,_,m⟩ := mem_biUnion.mp he; ⟨c,m⟩)
  refine ⟨Y,fun c v => (Y.hit_subset eq v c (U c) ?_).symm⟩
  exact fun e _ => ⟨And.right,fun mem => ⟨mem_biUnion.mpr ⟨c,mem_univ _,mem⟩,mem⟩⟩

variable [Fintype V] [Fintype E] [Fintype I] {R : Finset E}
    {A B : I → Finset V} {tests : Finset (Finset W)}
    {γ u l L η : ℝ} {μ d a : ℕ}

local notation "Q" => Shortcut.reserve A B (actual G R u)
local notation "g" => (γ/(μ:ℝ))

theorem expanded_rows (p : Shortcut.Data G R A B S d γ u l μ)
    (lp : 0 < L) (inj : Set.InjOn f (↑S : Set V)) (e : V → Option I)
    (Z : H.Painting (Fin r))
    (good : Z.Distributed (S.image f) (lift S f (importance (Q) e d a g L)) tests d)
    (hit : ∀ c, ∀ x ∈ S, (G.star (U c) x).Nonempty ↔ Z.hit c (f x))
    (hm : ∀ i, G.Matching (U i)) (dis : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ Y : (G.spanning (colors U)).Painting (Fin r),
      (∀ c, ∀ x ∈ S, (G.star (U c) x).Nonempty ↔ Y.hit c x) ∧
      (∀ x ∈ S, Y.freeCount x = Z.freeCount (f x)) ∧
      ∀ c, Energy (Q) (S.filter fun x => ¬ Y.hit c x ∧ e x = none) a d (10^8) g L ∧
        ∀ i, ((S.filter fun x => ¬ Y.hit c x ∧ e x = some i).card:ℝ) ≤ 2*10^8 := by
  obtain ⟨Y,hy⟩ := painting hm dis
  have eq (c) (x) (hx : x ∈ S) := (hy c x).symm.trans (hit c x hx)
  have row := distributed inj Y Z eq good
  refine ⟨Y,fun c x _ => hy c x,free_count Y Z eq,?_⟩
  have gp := div_pos p.gp (Nat.cast_pos (α := ℝ) |>.mpr p.mp)
  intro c
  refine ⟨missed_energy p.rows.1 (Nat.cast_pos.mp p.dp) gp lp row c _ ?_ ?_,
    missed_count p.rows.1 gp lp row c⟩
  · intro x hx
    obtain ⟨live,miss,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨live,miss⟩
  · exact fun _ hx => (mem_filter.mp hx).2.2

end
end MultiTotal.Expand

import MultiSwitch.Pads
import MultiSwitch.Stock
import MultiSwitch.Activate

/-! The exchange on the original names consumes available slots.
Only regular deficits will be passed to the artificial graph. -/

namespace MultiTotal.Switch

open Finset Stage Restore TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq E]

structure Switched (G : Graph V E) (C W S T : Finset E) (R : Finset V)
    (Q : V → Finset E) (L Z : I → Finset V) (β : I → ℝ)
    (d q t : ℕ) (γ : ℝ) (K U : Finset E) (r : V → ℕ) : Prop where
  removed : K ⊆ T
  matchK : G.Matching K
  inserted : U ⊆ S
  stock : Stock G (W ∪ U) (S \ U) L Z
  regular : ∀ x ∈ R, (G.star ((C \ K) ∪ U) x).card + r x = t
  off : ∀ x, x ∉ R → r x = 0
  low : ∀ x, r x ≤ (incoming G Q x \ Q x).card
  cost : ∀ x, ((G.star (univ.biUnion Q ∪ K) x).card:ℝ) +
    (G.star U x).card + r x ≤ 22*err d+2
  total : ∀ i, (((∑ z ∈ L i, r z) + ∑ z ∈ Z i, r z : ℕ):ℝ) ≤ unmatched d q γ (β i)

variable {G : Graph V E} {C W S T K U A D : Finset E}
    {R : Finset V} {L Z : I → Finset V} {β : I → ℝ}
    {Q : V → Finset E} {m r : V → ℕ} {d q t : ℕ} {γ : ℝ}

theorem Switched.covered (_h : Switched G C W S T R Q L Z β d q t γ K U r)
    (sub : C ⊆ W) : (C \ K) ∪ U ⊆ W ∪ U :=
  union_subset_union (sdiff_subset.trans sub) (Subset.refl _)

theorem Switched.inside (h : Switched G C W S T R Q L Z β d q t γ K U r) :
    ((C \ K) ∪ U) ∪ (S \ U) ⊆ C ∪ S :=
  activate_subset C S K U h.inserted

theorem Switched.bound (h : Switched G C W S T R Q L Z β d q t γ K U r)
    (a : Stage.Erasure G A D m d Q) (tiny : 2*err d ≤ d) (x : V) :
    r x ≤ d := by
  refine (h.low x).trans ((card_le_card sdiff_subset).trans ?_)
  exact Nat.cast_le (α := ℝ) |>.mp ((a.bound x).trans tiny)

theorem Switched.budget (h : Switched G C W S T R Q L Z β d q t γ K U r)
    (x : V) : ((G.star U x).card:ℝ) + r x ≤ 22*err d+2 := by
  exact le_trans (by rw [add_assoc]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)) (h.cost x)

theorem Switched.test (h : Switched G C W S T R Q L Z β d q t γ K U r)
    {H : Finset (Request V E)} {N μ : ℕ}
    (a : Chosen G A D R H m Q d N q μ γ)
    (Y : Finset V) (ys : Y ⊆ R) (hit : recv D Y ∈ H) :
    (∑ x ∈ Y, (r x:ℝ)) ≤ Restore.rate d N q μ γ * Y.card + err d := by
  apply le_trans _ (a.incoming_bound Y ys hit)
  exact sum_le_sum fun x _ => Nat.cast_le.mpr ((h.low x).trans (card_le_card sdiff_subset))

end
end MultiTotal.Switch

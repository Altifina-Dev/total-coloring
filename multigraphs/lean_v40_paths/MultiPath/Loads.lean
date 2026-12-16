import MultiPath.Core
import MultiPath.System
import MultiPath.Labels
import TotalColoring.RouteLoads

/-! The load estimates for a path counted once, with a separate
private leaf for every endpoint in a paired core. -/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk TotalColoring.Oriented
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m : ℕ} {u z γ d T τ : ℝ} {X : System C S m T τ}
    (b : BoundTo G U R F A B S u z γ d X)

open TotalColoring.Oriented.System

variable [Fintype C] [DecidableEq C]

include b

theorem BoundTo.row (j : C) (x : V) (hx : x ∈ S)
    (N : Node V C (Route V m) → Finset (Node V C (Route V m))) :
    let r := ∑ q ∈ (incidence S N).row (.inl x) j, TotalColoring.Oriented.full S X.weights q
    r ≤ 1 ∧ (¬ (G.star (U j) x).Nonempty → r = 0) ∧
      ((G.star (U j) x).Nonempty → 1 - τ ≤ r) := by
  dsimp only
  rw [real_row S N X.weights X.symmetric x hx j]
  refine ⟨X.upper j x,?_,?_⟩
  · intro miss
    have ng : ¬ X.good j x := by
      rw [(b.2.2 j).2.2.2]
      exact fun yes => miss (yes hx)
    simp only [X.zero j x ng, sum_const_zero]
  · intro hit
    apply X.lower
    rw [(b.2.2 j).2.2.2]
    exact fun _ => hit

theorem BoundTo.core {D : V → ℝ} {N η t l : ℝ}
    (p : ReserveData G R D A B S d N γ η u t l) (small : 4 * η ≤ 0.49 * z)
    (j : C) (i : I) :
    ∑ q ∈ testsAt m j (endsIn (A i ∪ B i)), TotalColoring.Oriented.full S X.weights q ≤
      3 * z * width (A i) (B i) := by
  rw [← b.1] at small ⊢
  refine X.endsIn_bound j _ (disjoint_left.mpr fun x hx hs => p.zones.out x hs i hx)
    ?_ ?_ ?_ (d := d) (η := η)
  · rw [card_union_of_disjoint (p.zones.ab i), Nat.cast_add, two_mul, width]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  · rw [(b.2.2 j).2.1]
    exact p.core_weight i
  · linarith only [mul_le_mul_of_nonneg_right small p.scale.dp.le,
      mul_le_mul_of_nonneg_left (p.pairs i).size (X.kernels j).factor_nn]

theorem BoundTo.name_load (j : C) (e : E) :
    ∑ q ∈ testsAt m j (fun _ _ _ r =>
      ∃ k, pick G R F u (X.K j) (r k).1 (r k).2 = some e), TotalColoring.Oriented.full S X.weights q ≤
      200 * ((m:ℝ) + 1) / (γ * d) := by
  refine le_trans ?_ ((X.traverse_bound j (G.a e) (G.b e)).trans_eq ?_)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨_,eq,k,hk⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_univ _,eq,k,pick_edge G R F u (X.K j) hk⟩
    · exact fun q _ _ => (TotalColoring.Oriented.bounds S X.weights X.nonneg q).1
  · rw [b.2.1]
    ring

end
end MultiTotal.Walk

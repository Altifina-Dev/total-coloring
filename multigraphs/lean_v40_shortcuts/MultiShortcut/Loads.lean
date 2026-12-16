import MultiShortcut.SystemData
import MultiPath.Labels
import TotalColoring.RouteLoads

/-! The load estimates for a path counted once, with a separate
private leaf for every endpoint in a core. -/

namespace MultiTotal.Shortcut

open Walk Finset Matrix TotalColoring.StoppedWalk TotalColoring.Oriented
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m μ : ℕ} {u z γ d T τ : ℝ} {X : System C S m T τ}
    (b : Shortcut.BoundTo G U R A B S u z γ d μ X)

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

theorem BoundTo.core {η L : ℝ}
    (p : Data G R A B S d γ u L μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z)
    (j : C) (i : I) :
    ∑ q ∈ testsAt m j (endsIn (A i ∪ B i)), TotalColoring.Oriented.full S X.weights q ≤
      3 * z * width (A i) (B i) := by
  rw [← b.1] at small ⊢
  refine X.endsIn_bound j _ (disjoint_left.mpr fun x hx hs => p.zones.out x hs i hx)
    ?_ ?_ ?_ (d := d) (η := η)
  · rw [card_union_of_disjoint (p.zones.ab i), Nat.cast_add, two_mul, width]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  · rw [(b.2.2 j).2.1]
    simp only [actual_row]
    exact total i
  · linarith only [mul_le_mul_of_nonneg_right small p.dp.le,
      mul_le_mul_of_nonneg_left (p.size i) (X.kernels j).factor_nn]

theorem BoundTo.name_load (j : C) (e : E) :
    ∑ q ∈ testsAt m j (fun _ _ _ r =>
      ∃ k, pick G R ∅ u (X.K j) (r k).1 (r k).2 = some e), TotalColoring.Oriented.full S X.weights q ≤
      200 * μ * ((m:ℝ) + 1) / (γ * d) := by
  refine le_trans ?_ ((X.traverse_bound j (G.a e) (G.b e)).trans_eq ?_)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨_,eq,k,hk⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_univ _,eq,k,pick_edge G R ∅ u (X.K j) hk⟩
    · exact fun q _ _ => (TotalColoring.Oriented.bounds S X.weights X.nonneg q).1
  · rw [b.2.1]
    ring

end
end MultiTotal.Shortcut

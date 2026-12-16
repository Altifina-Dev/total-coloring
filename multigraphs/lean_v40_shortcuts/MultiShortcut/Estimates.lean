import MultiShortcut.Legal
import MultiShortcut.Loads
import MultiPath.ForbidOriented

/-! The numerical and support conclusions of Proposition 14.7, Step 4.
The integer ℓ₃ is m + 1 and z is the core damping factor δ'.
A path is indexed by a color, two physical vertices and its list
of reserve jumps. The incidence representation uses its own private
leaf if the second end is outside the live set. -/

namespace MultiTotal.Shortcut

open Walk Finset Matrix TotalColoring.StoppedWalk TotalColoring.Oriented
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m μ : ℕ} {u z γ d T τ : ℝ} {X : System C S m T τ}
    (b : Shortcut.BoundTo G U R A B S u z γ d μ X)

open TotalColoring.Oriented.System TotalColoring.Selection
variable [Fintype C] [DecidableEq C]

structure PathEstimates (G : Graph V E) (U : C → Finset E) (R : Finset E)
    (A B : I → Finset V) (S : Finset V) (u z γ d : ℝ) (μ : ℕ)
    (X : System C S m T τ) : Prop where
  names : Shortcut.BoundTo G U R A B S u z γ d μ X
  matchings : ∀ j, G.Matching (U j)
  separate : Pairwise fun i j => Disjoint (U i) (U j)
  avoid : ∀ j, Disjoint (U j) R
  nonneg : ∀ q, 0 ≤ TotalColoring.Oriented.full S X.weights q
  row : ∀ j x, x ∈ S → ∀ N : Site V C m → Finset (Site V C m),
    let r := ∑ q ∈ (incidence S N).row (.inl x) j, TotalColoring.Oriented.full S X.weights q
    r ≤ 1 ∧ (¬ (G.star (U j) x).Nonempty → r = 0) ∧
      ((G.star (U j) x).Nonempty → 1 - τ ≤ r)
  entries : ∀ j x, x ∈ S → ∀ y, y ∈ S → ∀ N : Site V C m → Finset (Site V C m),
    (∑ q ∈ ((incidence S N).row (.inl x) j).filter
      (fun q => oppositeEnd first (last S) (.inl x) q = .inl y),
        TotalColoring.Oriented.full S X.weights q) = TotalColoring.Oriented.mass X.weights j x y ∧
      TotalColoring.Oriented.mass X.weights j x y = TotalColoring.Oriented.mass X.weights j y x ∧ TotalColoring.Oriented.mass X.weights j x y ≤ T
  cores : ∀ j i, ∑ q ∈ testsAt m j (endsIn (A i ∪ B i)),
    TotalColoring.Oriented.full S X.weights q ≤ 3 * z * width (A i) (B i)
  vertex : ∀ j v, ∑ q ∈ testsAt m j (through v),
    TotalColoring.Oriented.full S X.weights q ≤ 2 * ((m:ℝ) + 1) + 2
  edge : ∀ j e, ∑ q ∈ testsAt m j (fun _ _ _ r =>
      ∃ k, pick G R ∅ u (X.K j) (r k).1 (r k).2 = some e),
      TotalColoring.Oriented.full S X.weights q ≤ 200 * μ * ((m:ℝ) + 1) / (γ * d)
  forbidden : ∀ (D : Finset E) (s : ℝ), 0 ≤ s → (∀ x, ((G.star D x).card:ℝ) ≤ s) →
    ∀ j x, x ∈ S → ∀ N : Site V C m → Finset (Site V C m),
      (∑ q ∈ (incidence S N).row (.inl x) j,
        if ∃ k, ∃ e ∈ D, pick G R ∅ u (X.K q.1) (q.2.2.2.2 k).1 (q.2.2.2.2 k).2 = some e
        then TotalColoring.Oriented.full S X.weights q else 0) ≤
          100 * μ * ((m:ℝ) + 1) * s / (γ * d)

include b

set_option maxHeartbeats 1300000 in
theorem BoundTo.estimates {η L : ℝ}
    (p : Data G R A B S d γ u L μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z)
    (hm : ∀ j, G.Matching (U j)) (dis : Pairwise fun i j => Disjoint (U i) (U j))
    (avoid : ∀ j, Disjoint (U j) R) :
    PathEstimates G U R A B S u z γ d μ X := by
  refine ⟨b,hm,dis,avoid,fun q => (TotalColoring.Oriented.bounds S X.weights X.nonneg q).1,
    b.row,?_,b.core p total small,?_,b.name_load,?_⟩
  · intro j x hx y hy W
    exact ⟨real_entry S W X.weights X.symmetric x hx y hy j,
      X.symmetric j x hx y hy,X.entry j x y hy⟩
  · intro j v
    exact (X.through_bound j v).trans_eq (by ring)
  · intro D s sn fee j x hx W
    refine (forbid_real_row X G R ∅ u D j W sn fee x hx).trans_eq ?_
    rw [b.2.1]
    ring

end
end MultiTotal.Shortcut

import MultiMain.Candidates
import MultiMain.StageExchange

/-! Original virtual names after a full stage. The incoming deficit costs
at most two units of the stage error, while the allowance already
reserves twenty-three units for this transition. -/

namespace MultiTotal.Stage

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E B : Type} {d N t j l : ℕ} {γ θ : ℝ}

theorem Room.after_erasure (r : Room d θ γ) (w : Width d j) (limit : l * 2^j ≤ d) :
    Stage.changes d l θ γ + 2 * err d ≤ allowance d := by
  have steps : (l:ℝ) + 1 ≤ 2 * (Stage.ticks d:ℝ) + 1 := by exact_mod_cast w.stages l limit
  have en : 0 ≤ err d := by unfold err; positivity
  apply le_trans _ r.changes
  unfold Stage.changes
  push_cast
  linarith only [mul_le_mul_of_nonneg_right steps en, en]

variable [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {A R D : Finset E} {Q : V → Finset E} {m : V → ℕ}

theorem Erasure.candidate_supply (a : Erasure G R D m d Q)
    (reg : ∀ x, (G.star R x).card = t - 2^j + m x) (sub : R ⊆ A)
    (w : Width d j) (gp : 0 < γ) (room : Room d θ γ) (limit : l * 2^j ≤ d)
    (high : γ*d/2 ≤ t)
    (used : ∀ x, ((G.star (A \ D) x).card : ℝ) ≤ changes d l θ γ) (x : V) :
    γ*d/3 ≤ ((G.star (erasedSet R Q ∩ D) x).card : ℝ) := by
  have old : G.star (erasedSet R Q \ D) x ⊆ G.star (A \ D) x := by
    refine filter_subset_filter _ ?_
    intro e he
    obtain ⟨hit,out⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp hit).1,out⟩
  have cost := (Nat.cast_le.mpr (card_le_card old)).trans (used x)
  have incomingCost : ((incoming G Q x \ Q x).card : ℝ) ≤ 2 * err d :=
    (Nat.cast_le.mpr (card_le_card
      (show incoming G Q x \ Q x ⊆ incoming G Q x from sdiff_subset))).trans (a.bound x)
  have degree := a.degrees reg x
  rw [← Factor.retained G (erasedSet R Q) D x] at degree
  have exactDegree := congrArg (Nat.cast (R := ℝ)) degree
  simp only [Nat.cast_add] at exactDegree
  linarith only [cost, incomingCost, exactDegree, room.after_erasure w limit,
    room.supply w gp high]

/-- Every residual original name incident with a short-side vertex
is an eligible virtual name. The subset T may discard names elsewhere. -/
theorem Erasure.candidate_bounds [DecidableEq V] (a : Erasure G R D m d Q)
    (reg : ∀ x, (G.star R x).card = t - 2^j + m x) (sub : R ⊆ A)
    (w : Width d j) (gp : 0 < γ) (room : Room d θ γ) (limit : l * 2^j ≤ d)
    (high : γ*d/2 ≤ t) (td : t ≤ d)
    (used : ∀ x, ((G.star (A \ D) x).card : ℝ) ≤ changes d l θ γ)
    (T : Finset E) (L Z : B → Finset V)
    (keep : T ⊆ erasedSet R Q)
    (orig : ∀ i, ∀ z ∈ Z i, G.star (erasedSet R Q ∩ D) z ⊆ G.star T z)
    (area : 8 ≤ (N:ℝ)*γ) (size : ∀ i, 900*N*d ≤ (Z i).card)
    (cross : ∀ i, ∀ z ∈ Z i, ∀ e ∈ G.star T z, G.other z e ∈ L i)
    (simple : ∀ i, ∀ z ∈ Z i, Set.InjOn (G.other z) ↑(G.star T z))
    (sl : ∀ i, (∑ x ∈ L i, (incoming G Q x \ Q x).card) ≤ d)
    (sz : ∀ i, (∑ x ∈ Z i, (incoming G Q x \ Q x).card) ≤ d) (i : B) :
    let U := candidate_edges G T L Z i
    let q := fun x => (incoming G Q x \ Q x).card
    (∀ x, (U.filter fun e => e.1 = x).card ≤ d) ∧
    (∀ y, (U.filter fun e => e.2 = y).card ≤ d) ∧
    (∀ e ∈ U, e.1 ∈ L i ∧ e.2 ∈ Z i ∧ (G.view T).Adj e.1 e.2) ∧
    (2*(∑ x ∈ L i, q x) + 2*(∑ x ∈ Z i, q x) + 4*d)*d < U.card := by
  refine stage_candidates G T L Z (fun x => (incoming G Q x \ Q x).card)
    keep ?_ w.dp gp area size ?_ cross simple sl sz i
  · intro x
    exact (Nat.le_add_right _ _).trans ((a.degrees reg x).le.trans ((Nat.sub_le _ _).trans td))
  · intro b z hz
    exact (a.candidate_supply reg sub w gp room limit high used z).trans
      (Nat.cast_le.mpr (card_le_card (orig b z hz)))

end
end MultiTotal.Stage

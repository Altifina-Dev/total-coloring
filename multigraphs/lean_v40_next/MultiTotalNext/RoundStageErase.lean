import MultiTotalNext.RoundStageAllowance
import MultiTotalNext.RoundRestrict

/-!
# Directed choices of named edges after a full stage

At each vertex choose as many original residual edges as missed colors.
There is one incoming choice per chosen edge at the opposite endpoint.
Only a choice of that same name can be reciprocal, including at a
pair of vertices joined by two edges.
-/

namespace MultiTotal.Stage

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {A D : Finset E} {T : Finset (Finset V)} {d N j l t : ℕ} {θ γ : ℝ}
    {M : Fin (2 ^ j) → Finset E}

def incoming (G : Graph V E) (Q : V → Finset E) (x : V) :=
  (G.star univ x).filter (fun e => ∃ y, y ≠ x ∧ e ∈ Q y)

theorem erased {Q : V → Finset E} {m : V → ℕ}
    (deg : ∀ x, (G.star A x).card = t + m x)
    (eligible : ∀ x, Q x ⊆ G.star A x) (size : ∀ x, (Q x).card = m x) (x : V) :
    (G.star (A \ univ.biUnion Q) x).card + (incoming G Q x \ Q x).card = t := by
  have sub : univ.biUnion Q ⊆ A := by
    intro e he
    obtain ⟨y, _, hy⟩ := mem_biUnion.mp he
    exact (G.mem_star.mp (eligible y hy)).1
  have eq : G.star (univ.biUnion Q) x = Q x ∪ (incoming G Q x \ Q x) := by
    ext e
    constructor
    · intro he
      obtain ⟨h, inc⟩ := G.mem_star.mp he
      obtain ⟨y, _, hy⟩ := mem_biUnion.mp h
      by_cases this : e ∈ Q x
      · exact mem_union_left _ this
      have ne : y ≠ x := fun h => this (h ▸ hy)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨G.mem_star.mpr ⟨mem_univ _, inc⟩, y, ne, hy⟩, this⟩)
    · intro he
      rcases mem_union.mp he with mine | theirs
      · exact G.mem_star.mpr ⟨mem_biUnion.mpr ⟨x, mem_univ _, mine⟩,
          (G.mem_star.mp (eligible x mine)).2⟩
      · obtain ⟨hit, y, _, hy⟩ := mem_filter.mp (mem_sdiff.mp theirs).1
        exact G.mem_star.mpr ⟨mem_biUnion.mpr ⟨y, mem_univ _, hy⟩, (G.mem_star.mp hit).2⟩
  have total := Factor.star_sub G sub x
  rw [deg, eq, card_union_of_disjoint sdiff_disjoint.symm, size] at total
  omega

omit [Fintype V] in
theorem Picked.options (pick : Picked G A T d N j t (2^j) γ M)
    (w : Width d j) (gp : 0 < γ) (room : Room d θ γ) (limit : l * 2 ^ j ≤ d)
    (high : γ * d / 2 ≤ t) (reg : ∀ x, (G.star A x).card = t)
    (used : ∀ x, ((G.star (A \ D) x).card : ℝ) ≤ changes d l θ γ) (x : V) :
    γ * d / 3 + Round.missed G M x ≤
      ((G.star ((A \ univ.biUnion M) ∩ D) x).card : ℝ) := by
  let R := A \ univ.biUnion M
  have inc : G.star (R \ D) x ⊆ G.star (A \ D) x := by
    refine filter_subset_filter _ ?_
    intro e he
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp he).1).1, (mem_sdiff.mp he).2⟩
  have small : ((G.star (R \ D) x).card : ℝ) ≤ allowance d :=
    (Nat.cast_le.mpr (card_le_card inc)).trans ((used x).trans (room.bound w limit))
  have eq := Factor.retained G R D x
  have degree : (G.star R x).card = t - 2 ^ j + Round.missed G M x :=
    pick.degrees le_rfl reg x
  rw [degree] at eq
  have counts := congrArg (Nat.cast (R := ℝ)) eq
  simp only [Nat.cast_add] at counts
  change _ ≤ ((G.star (R ∩ D) x).card : ℝ)
  linarith only [counts, small, room.supply w gp high]

theorem Picked.erase (pick : Picked G A T d N j t (2^j) γ M)
    (w : Width d j) (gp : 0 < γ) (room : Room d θ γ) (limit : l * 2 ^ j ≤ d)
    (high : γ * d / 2 ≤ t) (reg : ∀ x, (G.star A x).card = t)
    (used : ∀ x, ((G.star (A \ D) x).card : ℝ) ≤ changes d l θ γ) :
    ∃ Q : V → Finset E, (∀ x, Q x ⊆ G.star ((A \ univ.biUnion M) ∩ D) x) ∧
      (∀ x, (Q x).card = Round.missed G M x) ∧
      ∀ x, (G.star ((A \ univ.biUnion M) \ univ.biUnion Q) x).card +
        (incoming G Q x \ Q x).card = t - 2 ^ j := by
  have enough (x) : Round.missed G M x ≤ (G.star ((A \ univ.biUnion M) ∩ D) x).card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (le_add_of_nonneg_left (by positivity)).trans (pick.options w gp room limit high reg used x)
  choose Q sub size using fun x => exists_subset_card_eq (enough x)
  exact ⟨Q, sub, size, erased (pick.degrees le_rfl reg)
    (fun x => (sub x).trans (filter_subset_filter _ inter_subset_left)) size⟩

end
end MultiTotal.Stage

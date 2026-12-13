import TotalColoring.KernelSystem

/-! Section 8. At an active host vertex the shortcut support is
contained in one opposite part. Ordinary jumps are host edges and
an actual matching step has at most one possible destination. -/

namespace TotalColoring.Host.Parts

open Finset Matrix StoppedWalk
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) (d : ℕ)

def routeOpposite (x : P.Vertex G L d) : Finset (P.Vertex G L d) :=
  univ.filter fun y => ∃ i, P.opposite i ≠ i ∧ x ∈ P.originalPart G L d i ∧
    y ∈ P.originalPart G L d (P.opposite i)

theorem routeOpposite_size (bound : P.Bounds G d L) (x : P.Vertex G L d) :
    (P.routeOpposite G L d x).card ≤ ⌈L+2⌉₊ * d := by
  by_cases ne : (P.routeOpposite G L d x).Nonempty
  · obtain ⟨y, hy⟩ := ne
    obtain ⟨i, _, hx, _⟩ := (mem_filter.mp hy).2
    have sub : P.routeOpposite G L d x ⊆ P.originalPart G L d (P.opposite i) := by
      intro z hz
      obtain ⟨j, _, xm, zm⟩ := (mem_filter.mp hz).2
      rwa [P.originalPart_unique G L d hx xm]
    refine (card_le_card sub).trans ?_
    rw [originalPart, card_map]
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    exact (bound.size _).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg d))
  rw [not_nonempty_iff_eq_empty.mp ne, card_empty]
  exact Nat.zero_le _

variable {L d} {r : ℕ} {J : Fin r → SimpleGraph (P.Vertex G L d)}
    (B : Oriented.System.Classes (P.unionGraph G J) (Fin r))
    (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]

theorem active_matching (c : Fin r) {x y : P.Vertex G L d} (hx : ¬P.aux G L d x)
    (pos : 0 < P.firstStep G B c x y) :
    ¬P.aux G L d y ∧ (B.edge c x y ∨ y ∈ P.routeOpposite G L d x) := by
  rw [firstStep, Matrix.add_apply, idle_off _ (mt (P.mem_dormant G L d x).mp hx), add_zero] at pos
  rcases P.matching_pos G B c pos with edge | ⟨i, ne, a, b, _⟩
  · obtain ⟨_, hit⟩ := B.sub edge
    exact ⟨hit.2.2, .inl edge⟩
  exact ⟨P.part_active G L d b, .inr (mem_filter.mpr ⟨mem_univ _, i, ne, a, b⟩)⟩

theorem active_jump {x y : P.Vertex G L d} {σ t : ℝ} (hx : ¬P.aux G L d x)
    (pos : 0 < damped (P.jumpMatrix G Q) (P.extraJump G Q) σ t x y) :
    ¬P.aux G L d y ∧ (Q.Adj x y ∨ y ∈ P.routeOpposite G L d x) := by
  by_cases adj : (P.strip G L d Q).Adj x y
  · exact ⟨adj.2.2, .inl adj.1⟩
  have ne : P.jumpShortcut G (P.jumpMatrix G Q) x y ≠ 0 := by
    intro eq
    simp [damped, extraJump, eq, P.jump_apply G Q x y, adj,
      idle_off _ (mt (P.mem_dormant G L d x).mp hx)] at pos
  obtain ⟨i, hi, a, b⟩ := P.jumpShortcut_ne G _ ne
  exact ⟨P.part_active G L d b, .inr (mem_filter.mpr ⟨mem_univ _, i, hi, a, b⟩)⟩

end
end TotalColoring.Host.Parts

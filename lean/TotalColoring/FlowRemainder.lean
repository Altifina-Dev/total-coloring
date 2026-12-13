import TotalColoring.FlowRemainderEarly
import TotalColoring.FlowRemainderScale
import TotalColoring.FlowMoved
import TotalColoring.FlowOpenChanges
import TotalColoring.FlowOpenHost
import TotalColoring.LateDegree

/-! The vertex test for open paths counts only newly altered colors.
Together with the transfer bound and the reserve this leaves enough
late colors outside the live zone. -/

namespace TotalColoring.Host.Parts

open Finset Oriented.System Selection Round
open scoped Classical
noncomputable section

variable {V I I₀ Z : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L τ₁ τ w θ K : ℝ} {d r n a : ℕ}
    {R : P.Rows G L d} {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {D : Oriented.System (Fin r) (P.liveZone G L d) n (τ₁ / d) τ}
    {X : Finset V} {A : Finset (Finset V)}
    {link : D.Link G X A (.inl : V ↪ P.Vertex G L d) w θ K}
    {S : D.Plan link a}
    {κ ν δ' δ b θ' ν' : ℝ}
    {H : Transfers (P.Vertex G L d) (Fin r)}
    {M next : Oriented.System.Classes (P.activeGraph G R) (Fin r)}
    {F : D.Zones b} {Y : I₀ → Finset (Site (P.Vertex G L d) (Fin r) n)}
    {weight : Z → P.Vertex G L d → ℝ} {K₀ : Trial (P.Vertex G L d) (Fin r) n → Prop}
    (moved : P.Moved G R B D link S κ ν δ' H M)
    (after : D.AfterSwitch link S F H Y (P.openPaths G L d r n) (P.openCount G L d r δ) M
      weight θ' ν' K₀ next)

include moved after in
theorem Moved.final_misses (small : (Real.log d)^2 ≤ eighth d) (x : P.Vertex G L d) :
    (Spread.misses next x : ℝ) ≤ Spread.misses B x + 2 * eighth d := by
  let T := univ.filter fun c => x ∈ H.used c
  let U := univ.filter fun c => changed K₀ c x
  have sub : (univ.filter fun c => next.free c x) ⊆
      (univ.filter fun c => B.free c x) ∪ (T ∪ U) := by
    intro c hc
    by_cases hit : x ∈ H.used c
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hit⟩))
    by_cases change : changed K₀ c x
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,change⟩))
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,fun y edge => ?_⟩)
    exact (mem_filter.mp hc).2 y ((after.stable c x y change).mpr
      ((moved.off c x y hit).mpr edge))
  have card : Spread.misses next x ≤ Spread.misses B x + (T.card + U.card) :=
    ((card_le_card sub).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left (card_union_le _ _) _)
  have old : (T.card : ℝ) ≤ eighth d := moved.sites x
  have change : (U.card : ℝ) ≤ eighth d :=
    (Nat.cast_le.mpr (after.open_colors x).le).trans
      ((Nat.floor_le (sq_nonneg (Real.log d))).trans small)
  rw [two_mul]
  exact (Nat.cast_le.mpr card).trans (by
    rw [Nat.cast_add, Nat.cast_add]
    exact add_le_add le_rfl (add_le_add old change))

variable {γ η s β : ℝ} {N j : ℕ} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {Tests : Finset (Finset (P.Vertex G L d))}

theorem WalkInput.remaining_degree (h : P.WalkInput G R Q N j γ η)
    (classes : P.Classes G R Q Tests J γ s) (real : P.Realized G R β)
    (cover : B.covers)
    (move : P.Moved G R B D link S κ ν δ' H M)
    (change : D.AfterSwitch link S F H Y (P.openPaths G L d r n) (P.openCount G L d r δ) M
      weight θ' ν' K₀ next)
    {p : ℕ} (card : r + p = d + 2) (rd : r ≤ d)
    (small : (Real.log d)^2 ≤ eighth d)
    (enough : 2 * Restore.allowance d + 2 * eighth d ≤ γ*d/5) :
    ∀ x ∉ P.liveZone G L d, next.remainder.degree x + 1 ≤ p := by
  intro x hx
  by_cases aux : P.aux G L d x
  · have zero : next.remainder.degree x = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero]
      exact eq_empty_of_forall_notMem fun y hy =>
        ((next.remainder.mem_neighborFinset x y).mp hy).1.2.1 aux
    omega
  obtain ⟨i, paired, hit⟩ := (P.active_cases G L d aux).resolve_left hx
  have first := h.initial_degree classes real cover i paired x hit
  have last := move.final_misses change small x
  have count : next.remainder.degree x + r = (P.activeGraph G R).degree x +
      Spread.misses next x := by
    have eq := next.remainder_degree x
    rw [Fintype.card_fin] at eq
    exact eq
  have bound : ((P.activeGraph G R).degree x : ℝ) + Spread.misses next x ≤ d := by
    linarith only [first,last,enough]
  have nat : (P.activeGraph G R).degree x + Spread.misses next x ≤ d := by
    exact_mod_cast bound
  omega

end
end TotalColoring.Host.Parts

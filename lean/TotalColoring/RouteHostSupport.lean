import TotalColoring.RouteHostSupportRows
import TotalColoring.SelectionLocalBranches

/-! Section 8. The nonauxiliary vertices form a closed set containing
every real start. This excludes the idle component from the route
count independently of the order of the graph. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset Reserve StoppedWalk
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    (h : P.WalkInput G R Q N j γ η)
    {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}
    (early : P.Early G R B w γ s) (half : d ≤ 2*r)
    {m b e β ε τ₁ τ : ℝ} {n : ℕ} (u : TestScale L γ η ε β m e b N d)
    (realized : P.Realized G R β) (mixed : P.Mixed G d L ε β)
    (z : Timing L γ m e b τ₁ τ n d)

theorem rowSupport :
    (h.system early half u realized mixed z).RowSupport ((1+⌈L+2⌉₊)*d) := by
  let D := h.system early half u realized mixed z
  let A := univ.filter fun x => ¬P.aux G L d x
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, P.aux_away G x ((P.mem_liveZone G L d x).mp hx)⟩
  · intro c x hx y hy
    have active := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases D.mem_steps.mp hy with edge | jump
    · exact (P.active_matching G B c active edge).1
    exact (P.active_jump G Q (σ := z.σ) (t := z.t) active jump).1
  · intro c x hx
    let row := univ.filter (B.edge c x)
    have one : row.card ≤ 1 := card_le_one.mpr fun _ hy _ hz =>
      B.unique (mem_filter.mp hy).2 (mem_filter.mp hz).2
    rw [add_mul, one_mul]
    refine le_trans (card_le_card ?_) ((card_union_le row (P.routeOpposite G L d x)).trans
      (Nat.add_le_add (one.trans h.ready.pos) (P.routeOpposite_size G L d h.bounds x)))
    intro y hy
    rcases (P.active_matching G B c (mem_filter.mp hx).2 (mem_filter.mp hy).2).2 with edge | opp
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, edge⟩)
    exact mem_union_right _ opp
  · intro c x hx
    let row := (P.host G R).neighborFinset x
    have size : row.card = d := by rw [SimpleGraph.card_neighborFinset_eq_degree, realized.regular x]
    rw [add_mul, one_mul]
    refine le_trans (card_le_card ?_) ((card_union_le row (P.routeOpposite G L d x)).trans
      (Nat.add_le_add size.le (P.routeOpposite_size G L d h.bounds x)))
    intro y hy
    rcases (P.active_jump G Q (σ := z.σ) (t := z.t)
      (mem_filter.mp hx).2 (mem_filter.mp hy).2).2 with edge | opp
    · exact mem_union_left _ (((P.host G R).mem_neighborFinset x y).mpr (h.jump.sub edge))
    exact mem_union_right _ opp

end TotalColoring.Host.Parts.WalkInput

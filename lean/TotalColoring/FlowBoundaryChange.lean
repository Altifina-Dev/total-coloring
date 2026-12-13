import TotalColoring.FlowBoundaryScale
import TotalColoring.FlowMoved
import TotalColoring.FlowOpenChanges
import TotalColoring.FlowOpenHost
import TotalColoring.FlowPlan

/-! A boundary count can change at an original vertex only if a
transfer or a selected path in this color visited that vertex.
Auxiliary edges neither create nor remove a boundary incidence. -/

namespace TotalColoring.Host.Parts

open Finset Oriented.System Selection Round
open scoped Classical
noncomputable section

private theorem count_change {V : Type} [DecidableEq V] (S T Y : Finset V)
    (same : ∀ x ∉ Y, x ∈ S ↔ x ∈ T) :
    |(S.card : ℝ) - T.card| ≤ Y.card := by
  have one (A B : Finset V) (keep : ∀ x ∉ Y, x ∈ A → x ∈ B) :
      (A.card : ℝ) ≤ B.card + (Y.card : ℝ) := by
    have sub : A ⊆ B ∪ Y := by
      intro x hx
      by_cases hit : x ∈ Y
      · exact mem_union_right _ hit
      exact mem_union_left _ (keep x hit hx)
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  have left := one S T (fun x hx => (same x hx).mp)
  have right := one T S (fun x hx => (same x hx).mpr)
  rw [abs_le]
  constructor <;> linarith only [left, right]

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

omit [Fintype I] in
theorem original_boundary {F₀ : SimpleGraph (P.Vertex G L d)}
    (N : Oriented.System.Classes F₀ (Fin r)) (c : Fin r) (i : I) :
    P.boundaryCount G (N.colorGraph c) i =
      (((P.originalPart G L d i).filter fun v => ∃ y : V, N.edge c v (.inl y)).card : ℝ) := by
  rw [P.boundaryCount_eq G N, originalPart, filter_map, card_map]
  rfl

include moved after

theorem Moved.boundary_delta (small : (2*(n:ℝ)+4) * (Real.log d)^2 ≤ eighth d)
    (c : Fin r) (i : I) :
    |P.boundaryCount G (next.colorGraph c) i - P.boundaryCount G (B.colorGraph c) i| ≤
      2 * eighth d := by
  let U := P.originalPart G L d i
  let A₁ := U ∩ H.used c
  let A₂ := U.filter (changed K₀ c)
  have a₁ : (A₁.card : ℝ) ≤ eighth d := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (moved.sets c _ (P.visit_block G R i))
    intro v hv
    obtain ⟨hit, used⟩ := mem_inter.mp hv
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hit
    exact mem_inter.mpr ⟨mem_map.mpr ⟨.inl (.inl ⟨x,hx⟩),mem_univ _,rfl⟩,used⟩
  have a₂ : (A₂.card : ℝ) ≤ eighth d := by
    refine (Nat.cast_le.mpr (after.open_part c i).le).trans ?_
    push_cast
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (sq_nonneg _)) (by positivity)).trans small
  rw [original_boundary next, original_boundary B]
  refine le_trans (count_change _ _ (A₁ ∪ A₂) ?_) ?_
  · intro v out
    rw [mem_filter, mem_filter]
    refine and_congr_right fun hv => ?_
    have first : v ∉ H.used c := fun hit => out (mem_union_left _ (mem_inter.mpr ⟨hv,hit⟩))
    have second : ¬changed K₀ c v := fun hit => out (mem_union_right _ (mem_filter.mpr ⟨hv,hit⟩))
    exact exists_congr fun y => (after.stable c v (.inl y) second).trans
      (moved.off c v (.inl y) first)
  · refine (Nat.cast_le.mpr (card_union_le A₁ A₂)).trans ?_
    rw [Nat.cast_add, two_mul]
    exact add_le_add a₁ a₂

end
end TotalColoring.Host.Parts

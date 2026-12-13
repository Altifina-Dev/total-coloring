import TotalColoring.FlowBoundaryInitial
import TotalColoring.FlowBoundaryChange

/-! Section 8, boundary counts after both stages. Summing the
uniform error over the early colors costs at most d times the
per-color error. This argument needs no bound on the part size. -/

namespace TotalColoring.Host.Parts

open Finset Oriented.System Selection Round
open scoped Classical
noncomputable section

structure AfterBoundary {V I : Type} [Fintype V] (P : Parts I V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {L : ℝ} {d r : ℕ} (γ : ℝ)
    (E : Oriented.System.Classes (P.physical G L d) (Fin r)) : Prop where
  dp : 0 < d
  gp : 0 < γ
  room : 3 * eighth d ≤ (d:ℝ)^((19:ℝ)/20)
  slack : (d:ℝ)^((19:ℝ)/10) ≤ γ * d * ((d:ℝ)^((19:ℝ)/20) - 2)
  ordinary : ∀ i, P.opposite i = i → ∀ c, E.count c (P.originalPart G L d i) ≤
    (P.load G i : ℝ) / d + 3 * eighth d
  all : ∀ i c, E.count c (P.originalPart G L d i) ≤ 2 * ((P.load G i : ℝ) / d) + 3 * eighth d
  total : ∀ i, |(∑ c, E.count c (P.originalPart G L d i)) - r * ((P.load G i : ℝ) / d)| ≤
    (d:ℝ)^((19:ℝ)/10)

private theorem summed {r d : ℕ} {γ : ℝ} {n : ℕ} (limits : BoundaryScale γ n d) (rd : r ≤ d)
    (f g : Fin r → ℝ) (base : ℝ) (change : ∀ c, |f c - g c| ≤ 2 * eighth d)
    (initial : |(∑ c, g c) - base| ≤ 14020 * d / γ) :
    |(∑ c, f c) - base| ≤ (d:ℝ)^((19:ℝ)/10) := by
  have drift : |(∑ c, f c) - ∑ c, g c| ≤ d * (2 * eighth d) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun c _ => change c)).trans ?_)
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rd) (by unfold eighth; positivity)
  have both := abs_sub_le (∑ c, f c) (∑ c, g c) base
  linarith only [drift, initial, both, limits.total]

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
    {γ η s : ℝ} {N j : ℕ} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    {Tests : Finset (Finset (P.Vertex G L d))}
    {test : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}

theorem WalkInput.boundary_after (h : P.WalkInput G R Q N j γ η)
    (classes : P.Classes G R Q Tests J γ s) (early : P.Early G R B test γ s)
    (moved : P.Moved G R B D link S κ ν δ' H M)
    (after : D.AfterSwitch link S F H Y (P.openPaths G L d r n) (P.openCount G L d r δ) M
      weight θ' ν' K₀ next)
    (half : d ≤ 2*r) (rd : r ≤ d) (limits : BoundaryScale γ n d) :
    P.AfterBoundary G γ (next.restrict (P.physical G L d)) := by
  let E := next.restrict (P.physical G L d)
  have change (i : I) (c : Fin r) :
      |E.count c (P.originalPart G L d i) - P.boundaryCount G (B.colorGraph c) i| ≤
        2 * eighth d := by
    rw [show E.count c (P.originalPart G L d i) = P.boundaryCount G (next.colorGraph c) i
      from P.physical_count_eq G next (R := R) (fun _ _ edge => edge.1) i c]
    exact moved.boundary_delta after limits.paths c i
  have ordinary (i : I) (fixed : P.opposite i = i) (c : Fin r) :
      E.count c (P.originalPart G L d i) ≤ (P.load G i : ℝ) / d + 3 * eighth d := by
    linarith only [(abs_le.mp (change i c)).2, early.ordinary i fixed c, limits.initial]
  refine ⟨h.ready.pos, h.gp, limits.room, limits.slack, ordinary, ?_, ?_⟩
  · intro i c
    by_cases fixed : P.opposite i = i
    · have nn : 0 ≤ (P.load G i : ℝ) / d := by positivity
      exact (ordinary i fixed c).trans (by linarith only [nn])
    have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr h.ready.pos
    have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr (by have := h.ready.pos; omega)
    have le : (P.load G i : ℝ) / r ≤ 2 * ((P.load G i : ℝ) / d) := by
      have half' : (d:ℝ) ≤ 2 * r := by exact_mod_cast half
      field_simp
      linarith only [mul_le_mul_of_nonneg_left half' (Nat.cast_nonneg (P.load G i))]
    have start := early.paired i fixed c
    rw [early.exact_count i fixed c] at start
    change E.count c (P.originalPart G L d i) ≤ _
    linarith only [start, le, limits.pair, (abs_le.mp (change i c)).2]
  · intro i
    refine summed limits rd _ _ _ (change i) ?_
    rw [classes.boundary_sum B early.cover i]
    exact (classes.totals h.reg h.ready h.bounds h.gp h.gl rd).1 i

end
end TotalColoring.Host.Parts

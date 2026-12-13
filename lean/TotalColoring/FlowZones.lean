import TotalColoring.FlowZonesCore
import TotalColoring.FlowZonesPartition
import TotalColoring.SwitchBalance

/-! Screen groups of at most 2d vertices, with one endpoint per
color in each group. This keeps the local inspection mass independent
of the largest paired core and retains the whole-core discrepancy bound. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset Oriented.System
open scoped Classical
noncomputable section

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
    (z : Timing L γ m e b τ₁ τ n d) (scale : 4 * η ≤ z.t)

omit [Fintype V] in
private theorem paired_source [DecidableEq (P.Vertex G L d)] (U : Finset (P.Vertex G L d))
    (hit : U ∈ P.pairedCores G L d) : ∃ i : P.Paired, P.originalCore G L d i.val = U := by
  obtain ⟨i, _, eq⟩ := mem_image.mp hit
  exact ⟨i, eq⟩

include h scale in
private theorem group_cut (y : P.Vertex G L d) :
    ∑ v ∈ Flow.Group.group (P.pairedCores G L d) (2*d) y,
      ∑ a, P.jumpMatrix G Q v a ≤ z.t * d := by
  have sub := Flow.Group.subset (P.pairedCores G L d) (2*d) y
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub
    (fun v _ _ => sum_nonneg fun a _ => (P.jump_actual_kernel G Q).nn v a)) ?_
  rcases Flow.Group.cases_core (P.pairedCores G L d) y with empty | ⟨hit, _⟩
  · rw [empty, sum_empty]
    exact mul_nonneg z.factor (Nat.cast_nonneg d)
  obtain ⟨i, eq⟩ := paired_source _ hit
  rw [← eq]
  exact (h.zone_cut i.val i.property).trans (mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg _))

def zones (pay : 4 * η ≤ z.t) : (h.system early half u realized mixed z).Zones (3 * z.t * d) where
  core := Flow.Group.group (P.pairedCores G L d) (2*d)
  m _ := d
  k _ := 1
  same := Flow.Group.same _ _ (P.grouping G L d).cores
  sameCap _ _ _ := rfl
  away y := by
    refine disjoint_left.mpr fun v hv live => ?_
    have mem := Flow.Group.subset (P.pairedCores G L d) (2*d) y hv
    rcases Flow.Group.cases_core (P.pairedCores G L d) y with empty | ⟨hit, _⟩
    · simp [empty] at mem
    exact P.liveZone_outside G L d v live _ hit mem
  size y := by
    have dp := h.ready.pos
    exact_mod_cast Flow.Group.size (P.pairedCores G L d) (2*d) (by positivity) y
  cut _ y := h.group_cut z pay y
  positive _ := Nat.one_pos
  budget _ := by
    change 3 * z.t * d ≤ 3 * z.t * d * ((1 : ℕ) : ℝ)
    rw [Nat.cast_one, mul_one]

theorem zones_roots (y) : (h.zones early half u realized mixed z scale).core y = ∅ ∨
    y ∈ (h.zones early half u realized mixed z scale).core y :=
  Flow.Group.roots (P.pairedCores G L d) (2*d) y

theorem zones_size (y) : ((h.zones early half u realized mixed z scale).core y).card ≤ 2*d :=
  Flow.Group.size (P.pairedCores G L d) (2*d) (Nat.mul_pos (by decide) h.ready.pos) y

theorem zones_k (y) : (h.zones early half u realized mixed z scale).k y = 1 := rfl

theorem zones_terminal {P₀ : Trial (P.Vertex G L d) (Fin r) n → Prop}
    (terminal : ∀ c y, ((testsAt n c (endsIn
      ((h.zones early half u realized mixed z scale).core y))).filter P₀).card ≤
      (h.zones early half u realized mixed z scale).k y)
    (i : I) (hi : P.opposite i ≠ i) (c : Fin r) :
    ((testsAt n c (endsIn (P.originalCore G L d i))).filter P₀).card ≤ ⌈P.width i / d⌉₊ :=
  Flow.Group.terminal_count _ (2*d) (P.grouping G L d).cores P₀ c
    (Nat.mul_pos (by decide) h.ready.pos) _ (P.originalCore_mem G L d i hi)
    (h.zone_slots i hi) (terminal c)

theorem zones_discrepancy {P₀ : Trial (P.Vertex G L d) (Fin r) n → Prop}
    {H : Transfers (P.Vertex G L d) (Fin r)}
    {G₀ : SimpleGraph (P.Vertex G L d)} {M : Oriented.System.Classes G₀ (Fin r)}
    (pack : (h.system early half u realized mixed z).Pack H P₀)
    (mat : (h.system early half u realized mixed z).Realization H M)
    (terminal : ∀ c y, ((testsAt n c (endsIn
      ((h.zones early half u realized mixed z scale).core y))).filter P₀).card ≤
      (h.zones early half u realized mixed z scale).k y)
    (i : I) (hi : P.opposite i ≠ i)
    (bal : BalancedSteps (h.system early half u realized mixed z) H M
      (P.originalPart G L d i) (P.originalPart G L d (P.opposite i))) (c : Fin r) :
    let U := P.originalPart G L d i
    let W := P.originalPart G L d (P.opposite i)
    |(pack.switched mat).discrepancy U W c - M.discrepancy U W c| ≤
      (⌈P.width i / d⌉₊ : ℝ) :=
  (pack.discrepancy_one mat _ _ bal c).trans (Nat.cast_le.mpr
    (h.zones_terminal early half u realized mixed z scale terminal i hi c))

end
end TotalColoring.Host.Parts.WalkInput

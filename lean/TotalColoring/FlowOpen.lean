import TotalColoring.FlowOpenBounds
import TotalColoring.FlowOpenHost
import TotalColoring.FlowPlan
import TotalColoring.FlowZonesCore

/-! The prepared host supplies all three open-path estimates with
constants independent of the order of the input graph. -/

namespace TotalColoring.Oriented.System

variable {Z V C : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {S : Finset V} {n d : ℕ} {τ₁ τ w θ B : ℝ}
    {G : SimpleGraph Z} [DecidableRel G.Adj] {X : Finset Z} {A : Finset (Finset Z)}
    {j : Z ↪ V} {D : System C S n (τ₁ / d) τ} {h : D.Link G X A j w θ B}

noncomputable abbrev Plan.openBeta {a : ℕ} (T : D.Plan h a) :=
  Selection.lambdaBeta T.epsilon T.gamma

end TotalColoring.Oriented.System

namespace TotalColoring.Host.Parts.WalkInput

open Finset StoppedWalk Oriented.System Selection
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
    {m b e β ε τ₁ τ w₀ θ : ℝ} {n : ℕ} (u : TestScale L γ η ε β m e b N d)
    (realized : P.Realized G R β) (mixed : P.Mixed G d L ε β)
    (z : Timing L γ m e b τ₁ τ n d)
    {X : Finset V} {A : Finset (Finset V)} {K : ℝ}
    (link : (h.system early half u realized mixed z).Link G X A
      (.inl : V ↪ P.Vertex G L d) w₀ θ K)

private theorem filter_bound {α : Type} [Fintype α] {p : α → Prop}
    {a b : DecidablePred p} {k : ℕ} (bound : (@Finset.filter α p a univ).card ≤ k) :
    (@Finset.filter α p b univ).card ≤ k := by
  rwa [Subsingleton.elim b a]

theorem open_tests {R₀ a : ℕ} {δ : ℝ}
    (T : (h.system early half u realized mixed z).Plan link R₀)
    (rd : r ≤ d) (support : (h.system early half u realized mixed z).RowSupport a)
    (low : 5*η ≤ z.t) (budget : T.openBeta*z.t ≤ δ/10) :
    (h.system early half u realized mixed z).OpenBounds link T
      (P.openPaths G L d r n) (P.openCount G L d r δ)
      (openMean L T.openBeta n) δ
      (⌈4002*L*(d:ℝ)⌉₊ * (r * routeCap n a)) (2*(2*n+4)+2) := by
  let D := h.system early half u realized mixed z
  have lp := h.ready.scale
  have large (i : I) : 9/10*(d:ℝ) ≤ P.openWidth d i := by
    rw [openWidth]
    split
    next hi =>
      refine le_trans ?_ ((h.sizes.low i hi).trans (le_max_left _ _))
      linarith only [Nat.cast_nonneg (α := ℝ) d]
    linarith only [Nat.cast_nonneg (α := ℝ) d]
  have away (i : I) : Disjoint (P.openCore G L d i) (P.liveZone G L d) := by
    rw [openCore]
    split
    next hi =>
      exact disjoint_right.mpr fun x hx =>
        P.liveZone_outside G L d x hx _ (P.originalCore_mem G L d i hi)
    simp
  have size (i : I) : ((P.openCore G L d i).card : ℝ) ≤ 2*P.openWidth d i := by
    by_cases hi : P.opposite i ≠ i
    · simpa only [openCore, openWidth, ite_eq_left hi] using h.zone_size i hi
    simp [openCore, openWidth, not_ne_iff.mp hi]
  have weight (i : I) (c : Fin r) :
      ∑ y ∈ P.openCore G L d i, ∑ v, D.R c y v ≤ D.t*P.openWidth d i := by
    by_cases hi : P.opposite i ≠ i
    · rw [openCore, openWidth, ite_eq_left hi, ite_eq_left hi]
      exact (h.zone_cut i hi).trans (h.zone_scale low i hi)
    rw [openCore, openWidth, ite_eq_right hi, ite_eq_right hi, sum_empty]
    exact mul_nonneg z.factor (Nat.cast_nonneg _)
  have card : Fintype.card (Fin r) ≤ d := by simpa only [Fintype.card_fin] using rd
  have res := D.open_bounds link T (P.originalPart G L d) (P.openCore G L d) (P.openWidth d)
    lp card support (open_part_size realized lp) (open_core_size realized lp)
    (fun x => filter_bound (P.open_part_few G L d x))
    (fun x => filter_bound (P.open_core_few G L d x)) away large size weight z.factor budget
  rw [Fintype.card_fin] at res
  exact res

end
end TotalColoring.Host.Parts.WalkInput

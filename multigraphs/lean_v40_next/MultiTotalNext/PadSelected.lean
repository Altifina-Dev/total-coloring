import MultiTotalNext.PadAbsorb
import MultiTotalNext.SelectedBounds

/-!
## The regular host for the selected cores

Join the first family and the enlarged parts of the subsequent selection.
The exterior estimate of the selection applies unchanged. The bounds on
part sizes and on retained degrees supply the long-side demands.
-/

namespace MultiTotal.Graph.Selection

open Finset TotalColoring.Host TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    [DecidableRel G.underlying.Adj] {D n N J : ℕ} {α : ℕ → ℝ} {β γ r μ : ℝ}
    {A : Finset (Finset V)} (P : G.Selection D n N J α β γ (univ \ covered A)) (T : P.Tests)

theorem host_away : ∀ S ∈ A, ∀ i, Disjoint S ((P.absorb T).enlarged G D i) := by
  intro S hs i
  exact disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp (P.enlarged_sub T i hy)).2 (mem_covered.mpr ⟨S, hs, hx⟩)

theorem host_exterior (x : V) :
    x ∈ (P.absorb T).exterior G D ↔ (∀ S ∈ A, x ∉ S) ∧
      (∀ i, x ∉ (P.absorb T).enlarged G D i) := by
  constructor
  · intro hx
    refine ⟨fun S hs h => ?_, fun i =>
      disjoint_left.mp ((P.absorb T).exterior_away G D i) hx⟩
    exact (mem_sdiff.mp ((P.coverage T x).mpr (.inl hx))).2 (mem_covered.mpr ⟨S, hs, h⟩)
  · rintro ⟨a, b⟩
    have mem : x ∈ univ \ covered A := by
      refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
      obtain ⟨S, hs, hx⟩ := mem_covered.mp h
      exact a S hs hx
    exact ((P.coverage T x).mp mem).resolve_right (fun ⟨i, hi⟩ => b i hi)

variable (bound : G.delta ≤ D) (dp : 0 < D) (family : FirstFamily G.underlying D r μ A)

abbrev hostParts (bound : G.delta ≤ D) (dp : 0 < D) (family : FirstFamily G.underlying D r μ A) :=
  (P.absorb T).hostParts bound dp family (P.host_away T)

theorem host_bounds (hr : 100 * r ≤ 1) (hm : μ ≤ 1 / 10000)
    (small : rate N n ≤ 1) (initial : 1 / (n : ℝ) ≤ 1 / 10000)
    (scale : ∀ s, T.test s → 2 * T.threshold s ≤ 1 / 10000) :
    G.PadBounds (P.hostParts T bound dp family) N D :=
  (P.absorb T).hostParts_bounds bound dp family (P.host_away T) hr hm
    (P.expanded_size T bound dp small) (P.expanded_degree T bound dp initial scale)

theorem host_gap : G.OutsideGap (P.hostParts T bound dp family) N D β :=
  (P.absorb T).hostParts_gap bound dp family (P.host_away T) (P.host_exterior T)
    (P.outside_gap T)

/-- Build the host without any additional hypotheses on the boundary loads. -/
theorem build_host (ready : Ready N D) (reg : ∀ v, G.deg v = D) (mult : G.mu ≤ 2)
    (hr : 100 * r ≤ 1) (hm : μ ≤ 1 / 10000) (hb : β ≤ 1 / 2)
    (small : rate N n ≤ 1) (initial : 1 / (n : ℝ) ≤ 1 / 10000)
    (scale : ∀ s, T.test s → 2 * T.threshold s ≤ 1 / 10000) :
    let Q := P.hostParts T bound dp family
    ∃ B : G.PadGraphs Q N D,
      (∀ i, PadSpec N D (G.padDemand Q N D i) (B i)) ∧
      (∀ v, (G.padHost Q B).deg v = D) ∧ (G.padHost Q B).mu ≤ 2 ∧
      ∀ U : Finset (G.PadVertex Q N D), U.card ≤ N * D →
        2 * (((G.padHost Q B).inside U).card : ℝ) ≤ (1 - β) * D * U.card :=
  G.build_padHost _ ready reg mult (P.host_bounds T bound dp family hr hm small initial scale)
    hb (P.host_gap T bound dp family)

end
end MultiTotal.Graph.Selection

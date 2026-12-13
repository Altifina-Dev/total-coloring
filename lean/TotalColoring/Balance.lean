import TotalColoring.BalanceEarly

/-! Section 6, balanced early colors. A single threshold works
for every order, every host and every admissible triple of tests. -/

namespace TotalColoring.Host.Parts

open Finset Round Kempe
open scoped Classical

theorem balance_early (L γ s : ℝ) (lp : 1 ≤ L) (gp : 0 < γ) (gl : γ ≤ 1) (big : 128 < γ*s) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
      (G : SimpleGraph V) [DecidableRel G.Adj] (R : P.Rows G L d)
      (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]
      (T : Finset (Finset (P.Vertex G L d))) (r : ℕ)
      (J : Fin r → SimpleGraph (P.Vertex G L d)),
      G.IsRegularOfDegree d → P.Bounds G d L → (P.host G R).IsRegularOfDegree d →
      r ≤ d → d ≤ 2*r → P.Classes G R Q T J γ s →
      ∀ w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ,
      (∀ i x y, w i x y = w i y x) → (∀ i x y, 0 ≤ w i x y ∧ w i x y ≤ 1) →
      (∀ x ∈ P.liveZone G L d, 0 < requests J x →
        ∑ i, ∑ y ∈ P.liveZone G L d, w i x y * requests J y ≤ 3 * d) →
      ∃ B : Oriented.System.Classes (P.unionGraph G J) (Fin r), P.Early G R B w γ s := by
  obtain ⟨A,threshold⟩ := balance_scale γ s gp big
  obtain ⟨B,watch⟩ := Spread.watch_scale γ gp
  obtain ⟨C,ready⟩ := eventually_ready lp
  refine ⟨max (max A B) C, ?_⟩
  intro d hd V I _ _ P G _ R Q _ T r J reg bounds host rd half a w symm range rows
  obtain ⟨dab,dc⟩ := max_le_iff.mp hd
  obtain ⟨da,db⟩ := max_le_iff.mp dab
  have large := ready d dc
  have dp := large.pos
  have small := threshold d da r half
  have start (x) (hx : x ∈ P.liveZone G L d) (pos : 0 < Spread.misses a.physical x) :
      ∑ i, Spread.mass a.physical (P.liveZone G L d) (w i x) ≤ 3 * d := by
    refine le_trans ?_ (rows x hx (by rwa [← a.physical_requests x hx]))
    refine sum_le_sum fun i _ => sum_le_sum fun y hy => ?_
    unfold Spread.misses
    rw [a.physical_requests y hy, mul_comm]
  have extra (S) (hs : S ∈ P.watch G R) :=
    watch d db S (fun x => (Spread.misses a.physical x : ℝ)) (a.watch_total lp gp gl S hs)
  obtain ⟨M,cover,good,spread⟩ :=
    Spread.simultaneous (P.grouping G L d) (P.liveZone_outside G L d) a.physical_covers
      dp (by rw [Fintype.card_fin]; exact half) (P.watch G R) (P.watch_subset G R)
      (P.watch_few G R host) extra w symm range start
  exact ⟨M, a.early M reg large bounds gp gl rd (by omega) small cover good spread⟩

end TotalColoring.Host.Parts

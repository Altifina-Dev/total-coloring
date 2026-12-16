import MultiTotalNext.PadSelected
import MultiTotalNext.RoundSpanning

/-!
## The matching law on the actual padded graph

The gap threshold is the integer N times the regular degree D. Each
surviving copy, auxiliary edge and virtual edge has the same marginal.
The law also specifies the missed probability at every vertex.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
    {D n N J : ℕ} {α : ℕ → ℝ} {β γ r μ : ℝ} {A : Finset (Finset V)}

def HostGap (G : Graph V E) (D N : ℕ) (β : ℝ) : Prop :=
  ∀ U : Finset V, U.card ≤ N * D →
    2 * ((G.inside U).card : ℝ) ≤ (1 - β) * D * U.card

def HostLaw [DecidableEq E] (G : Graph V E) (D N : ℕ) : Prop :=
  Round.Law G univ (fun _ => (1 - 1 / ((N * D : ℕ) : ℝ)) / D) (1 / ((N * D : ℕ) : ℝ))

theorem host_law [DecidableEq E] (reg : ∀ x, G.deg x = D) (hm : G.mu ≤ 2)
    (pos : 0 < N * D) (hb : 0 < β) (hd : 2 / β + 2 ≤ (D : ℝ))
    (gap : G.HostGap D N β) : G.HostLaw D N := by
  have law := G.uniform_law univ reg hm pos hb hd (fun U sm => by
    rw [inter_univ]
    exact gap U sm)
  simpa only [HostLaw, mem_univ, ↓reduceIte] using law

namespace Selection

variable [DecidableRel G.underlying.Adj]
    (P : G.Selection D n N J α β γ (univ \ covered A)) (T : P.Tests)
    (bound : G.delta ≤ D) (dp : 0 < D) (family : FirstFamily G.underlying D r μ A)

theorem build_host_law (ready : Ready N D) (reg : ∀ v, G.deg v = D) (mult : G.mu ≤ 2)
    (hr : 100 * r ≤ 1) (hm : μ ≤ 1 / 10000) (hb : β ≤ 1 / 2)
    (small : rate N n ≤ 1) (initial : 1 / (n : ℝ) ≤ 1 / 10000)
    (scale : ∀ s, T.test s → 2 * T.threshold s ≤ 1 / 10000)
    (bp : 0 < β) (large : 2 / β + 2 ≤ (D : ℝ)) :
    let Q := P.hostParts T bound dp family
    ∃ B : G.PadGraphs Q N D,
      (∀ i, PadSpec N D (G.padDemand Q N D i) (B i)) ∧
      (∀ v, (G.padHost Q B).deg v = D) ∧ (G.padHost Q B).mu ≤ 2 ∧
      (G.padHost Q B).HostGap D N β ∧ (G.padHost Q B).HostLaw D N := by
  obtain ⟨B, pads, regular, mu, gap⟩ :=
    P.build_host T bound dp family ready reg mult hr hm hb small initial scale
  have hN : 1 ≤ N := by exact_mod_cast ready.scale
  exact ⟨B, pads, regular, mu, gap, host_law regular mu (Nat.mul_pos hN dp) bp large gap⟩

end Selection

end
end MultiTotal.Graph

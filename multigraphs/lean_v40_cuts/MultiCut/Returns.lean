import MultiCut.Certificate
import MultiCut.Routed

/-! The return estimate is for the same assignments that determined
the matching family. No new choice of a reserve is made here. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

set_option maxHeartbeats 2000000 in
theorem routed {q α n t₀ ε : ℝ} (qp : 0 < q) (ap : 0 < α) (al : α ≤ 1/2)
    (host : ∀ x, (H).deg x = d) (hd : OriginalDensity G P d N q α) (size : 1.9 * n ≤ N)
    (bound : ErrorBound d j t (4*share j) n (q*α/100))
    (tiny : 2.5 * (q*α/100) ≤ 0.9 * n) (small : 1000 * η ≤ 1) (tp : 0 < t₀)
    (enough : 4 / t₀ ≤ n) (lp : 0 < L) (ep : 0 < ε)
    (budget : t₀ + 2 * (100 / (4*share j)) ^ 2 * q + 600 * n * ε / (4*share j) ≤ 1 / L)
    (chosen : ForCounts G P Q j r (routingTime (4*share j) n t₀ q α) θ η t ε L) :
    Routed G P Q j r (routingTime (4*share j) n t₀ q α) θ η t ε L := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,c,go⟩ := chosen
  refine ⟨K',inst,A,B,S,R,R',F,k,c,?_⟩
  have cut := c.certificate qp ap al host rfl hd size bound
  have p := c.final
  unfold Prepared at p
  have ret := p.returns_restored small (fun x _ => c.same x) cut tiny lp tp ep.le enough budget
  exact ⟨ret,go ret⟩

end
end MultiTotal.Stage

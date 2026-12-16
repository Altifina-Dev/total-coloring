import MultiMain.Virtual
import MultiMain.VirtualScale
import MultiMain.Scope

/-!
## Virtual supply on the receiving set

The numerical hypothesis of Section 5 suffices for the threshold, and
every receiving vertex belongs to a part of the actual padded host.
-/

namespace MultiTotal

open Finset Factor Protect TotalColoring.Host TotalColoring.Split
open scoped Classical
noncomputable section

theorem Protect.virtual_small {N : ℕ} {η z : ℝ} (large : 3 ≤ N) (pos : 0 < z)
    (bound : 24 * η / z ≤ 1 / (N : ℝ)) : 48 * η < z := by
  have third := bound.trans (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3)
    (by exact_mod_cast large))
  linarith only [(div_le_iff₀ pos).mp third, pos]

namespace Graph

variable {V E I Q : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N n j k h : ℕ} (J : G.PadGraphs P N d)
    [DecidableEq Q] {lab : G.PadVertex P N d → (G.padHost P J).EdgeType → Q}
    {R W : Finset (G.padHost P J).EdgeType} {η z : ℝ}

theorem working_receivers (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (J i))
    (split : OnOriginal (G.padHost P J) R W lab d n j k h) (hj : 2 ≤ j)
    (trim : 2 * ((2^j : ℕ) : ℝ) + 1 ≤ (d : ℝ) / 10)
    (budget : (24 * η * d + 9 * err d) / z ≤ (d : ℝ) / 2) :
    ∀ v ∈ (receivers P d).map (Function.Embedding.inl : V ↪ G.PadVertex P N d),
      (24 * η * d + 9 * err d) / z ≤
        (((G.padHost P J).star (W.filter (G.pruneLayout pads).virtualEdge) v).card : ℝ) := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
  obtain ⟨i, _, _, hi⟩ := (receivers_iff P d x).mp hx
  exact G.working_virtual P J pads split hj trim budget i x hi

end Graph
end
end MultiTotal

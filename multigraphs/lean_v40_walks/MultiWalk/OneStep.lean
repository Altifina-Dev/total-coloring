import MultiWalk.Actual
import MultiMain.ProjectPairs
import MultiMain.StageTotals
import MultiBalance.StripData

/-!
## Step 1 of Theorem 5.4

The miss vector is supported on the live vertices. A step into that set
has no shortcut contribution. Grouping edge names by their other endpoint
costs at most the host multiplicity, so the neighborhood test of
Theorem 5.2 controls the entire one-step average.
-/

namespace MultiTotal.Walk

open Finset Graph Stage Protect TotalColoring.Host
open scoped Classical

variable {V E I : Type} [Fintype E]

theorem actual_non_neighbor [DecidableEq E] (G : Graph V E) (R : Finset E) (u : ℝ)
    {x y : V} (out : ¬ (G.view univ).Adj x y) : actual G R u x y = 0 := by
  have empty : G.bundle x y = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    exact out (bundle_edge x y (card_pos.mpr ⟨e, he⟩))
  simp [actual_apply, empty]

variable [Fintype V]

theorem actual_weighted [DecidableEq E] (G : Graph V E) (R : Finset E) {u : ℝ}
    (up : 0 ≤ u) (hm : G.mu ≤ 2) {Q : Matrix V V ℝ} {m : V → ℕ} {S T : Finset V}
    {x : V} (sub : T ⊆ S) (cover : ∀ y ∈ S, (G.view univ).Adj x y → y ∈ T)
    (jump : ∀ y ∈ S, Q x y = actual G R u x y)
    {c : ℝ} (test : (∑ y ∈ T, (m y : ℝ)) ≤ c) :
    (∑ y ∈ S, Q x y * (m y : ℝ)) ≤ 2 / u * c := by
  calc
    _ = ∑ y ∈ T, Q x y * (m y : ℝ) := by
      symm
      refine sum_subset sub ?_
      intro y hy miss
      rw [jump y hy, actual_non_neighbor G R u (fun adj => miss (cover y hy adj)), zero_mul]
    _ ≤ ∑ y ∈ T, 2 / u * (m y : ℝ) := by
      refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [jump y (sub hy)]
      simpa only [Nat.cast_ofNat] using actual_cap G R up hm x y
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left test (div_nonneg (by norm_num) up)

theorem one_step [Fintype I] (G : Graph V E) (P : Parts I V) {N d : ℕ}
    (pads : G.PadGraphs P N d) [DecidableEq (G.padHost P pads).EdgeType]
    (R : Finset (G.padHost P pads).EdgeType) {u γ η : ℝ}
    {Q : Matrix (G.PadVertex P N d) (G.PadVertex P N d) ℝ} {m : G.PadVertex P N d → ℕ}
    (up : 0 ≤ u) (hm : (G.padHost P pads).mu ≤ 2) (totals : Totals G P pads m γ η)
    (jump : ∀ x y, y ∈ live G P N d → Q x y = actual (G.padHost P pads) R u x y)
    (x : G.PadVertex P N d) :
    (∑ y ∈ live G P N d, Q x y * (m y : ℝ)) ≤ 2 * (20 + 30 / γ) * d / (N * u) := by
  have cover : ∀ y ∈ live G P N d, ((G.padHost P pads).view univ).Adj x y →
      y ∈ regionNeighbors G P pads x := by
    intro y hy adj
    rw [regionNeighbors, mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨adj, (mem_filter.mp hy).2⟩
  refine (actual_weighted (G.padHost P pads) R up hm (live_neighbors G P pads x)
    cover (jump x) (totals.neighbors x)).trans_eq ?_
  rw [div_mul_div_comm, mul_comm u]
  ring

theorem one_step_scale {γ l d N u : ℝ} (gp : 0 < γ) (gl : γ ≤ 1) (ln : 0 ≤ l)
    (dp : 0 < d) (big : 10 * (1 + l) * (20 + 30 / γ) / γ ≤ N) (enough : γ * d / 5 ≤ u) :
    (γ / 100 + l) * (2 * (20 + 30 / γ) * d / (N * u)) ≤ 1 := by
  have np : 0 < N := lt_of_lt_of_le (by positivity) big
  have up : 0 < u := lt_of_lt_of_le (by positivity) enough
  rw [← mul_div_assoc, div_le_iff₀ (mul_pos np up), one_mul]
  refine (mul_le_mul_of_nonneg_right (show γ / 100 + l ≤ 1 + l by linarith only [gl])
    (by positivity : 0 ≤ 2 * (20 + 30 / γ) * d)).trans ?_
  have nd := mul_le_mul_of_nonneg_right ((div_le_iff₀ gp).mp big) dp.le
  have nu := mul_le_mul_of_nonneg_left enough np.le
  linarith only [nd, nu]

end MultiTotal.Walk

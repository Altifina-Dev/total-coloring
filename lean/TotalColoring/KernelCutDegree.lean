import TotalColoring.KernelJump
import TotalColoring.KernelDormant
import TotalColoring.Coarea

/-! Section 7. Compare the two cuts at the original sampling rate.
Within a set of physical vertices stripping changes no internal edge.
Only the vertex degrees have to be recomputed after stripping. -/

namespace TotalColoring.Host.Parts

open Finset Reserve Split Extraction
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L γ β : ℝ} {d N j : ℕ}
    (R : P.Rows G L d) (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]
    (jump : Jump (P.host G R) Q (P.lab G R) d N j)

theorem jump_cut_eq (U : Finset (P.Vertex G L d)) :
    cut (P.strip G L d Q) U = Q.maxDegree * StoppedWalk.cut (P.jumpMatrix G Q) U := by
  rw [cut, cross, StoppedWalk.cut, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [degreeTo, ← sum_boole, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [P.jump_apply]
  by_cases e : (P.strip G L d Q).Adj x y
  · have dp : 0 < Q.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨y, (Q.mem_neighborFinset x y).mpr e.1⟩
    have mp : (0 : ℝ) < Q.maxDegree := Nat.cast_pos.mpr (dp.trans_le (Q.degree_le_maxDegree x))
    rw [ite_eq_left e, ite_eq_left e, mul_div_cancel₀ _ mp.ne']
  · simp [e]

theorem strip_volume (U : Finset (P.Vertex G L d)) (physical : ∀ x ∈ U, ¬ P.aux G L d x) :
    2 * edges Q U + cut (P.strip G L d Q) U =
      ∑ x ∈ U, ((P.strip G L d Q).degree x : ℝ) := by
  rw [edges, ← sum_degreeTo_self, cut, cross, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have eq : U.filter (Q.Adj x) = U.filter ((P.strip G L d Q).Adj x) :=
    filter_congr fun y hy => ⟨fun e => ⟨e, physical x hx, physical y hy⟩, fun h => h.1⟩
  have inside : degreeTo Q U x = degreeTo (P.strip G L d Q) U x := by
    rw [degreeTo, degreeTo, eq]
  rw [inside, degreeTo_compl]

theorem strip_live_degree (sub : Q ≤ P.host G R) (x) (hx : x ∈ P.liveZone G L d) :
    (P.strip G L d Q).degree x = Q.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext y
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, P.strip_live G R Q sub x hx]

include jump

theorem jump_actual_degree (reg : (P.host G R).IsRegularOfDegree d)
    (x : P.Vertex G L d) (physical : ¬ P.aux G L d x) :
    |((P.strip G L d Q).degree x : ℝ) -
      share j * (P.strip G L d (P.host G R)).degree x| ≤ 5 := by
  rcases P.active_cases G L d physical with live | ⟨i, paired, hit⟩
  · rw [P.strip_live_degree G R Q jump.sub x live,
      P.strip_live_degree G R (P.host G R) le_rfl x live, reg x, abs_le]
    obtain ⟨lo, hi⟩ := jump.degree x
    constructor <;> linarith only [lo, hi]
  · obtain ⟨v, hv, rfl⟩ := mem_map.mp hit
    have est := jump.classes (.inl v) false
    rw [P.jump_exit_label G R Q jump.sub i paired v hv,
      P.jump_exit_label G R (P.host G R) le_rfl i paired v hv] at est
    exact est

theorem jump_cut_comparison (reg : (P.host G R).IsRegularOfDegree d)
    (U : Finset (P.Vertex G L d)) (size : U.card ≤ N)
    (physical : ∀ x ∈ U, ¬ P.aux G L d x) :
    share j * cut (P.strip G L d (P.host G R)) U ≤
      cut (P.strip G L d Q) U + (5 + 46 * err d) * U.card := by
  have degrees := sum_le_sum (s := U) (fun x hx =>
    (abs_le.mp (P.jump_actual_degree G R Q jump reg x (physical x hx))).1)
  rw [sum_const, nsmul_eq_mul, sum_sub_distrib, ← mul_sum,
    ← P.strip_volume G Q U physical, ← P.strip_volume G (P.host G R) U physical] at degrees
  linarith only [degrees, (abs_le.mp (jump.close U size)).2]

theorem jump_actual_cut (share_eq : share j = γ / 4) (reg : (P.host G R).IsRegularOfDegree d)
    (gp : 0 < γ) (bp : 0 < β) (scale : (5 + 46 * err d) * (N : ℝ) ≤ γ * β * d ^ 2 / 2)
    (U : Finset (P.Vertex G L d)) (size : U.card ≤ N)
    (physical : ∀ x ∈ U, ¬ P.aux G L d x)
    (small : StoppedWalk.cut (P.jumpMatrix G Q) U < 3.5 * β * d) :
    cut (P.strip G L d (P.host G R)) U ≤ 6 * β * (d : ℝ) ^ 2 := by
  have maxBound : (Q.maxDegree : ℝ) ≤ share j * d := by
    have le := Q.maxDegree_le_of_forall_degree_le ⌊share j * d⌋₊
      (fun x => Nat.le_floor (jump.degree x).2)
    exact (Nat.cast_le.mpr le).trans (Nat.floor_le (by rw [share_eq]; positivity))
  have comp := P.jump_cut_comparison G R Q jump reg U size physical
  rw [P.jump_cut_eq G Q U, share_eq] at comp
  rw [share_eq] at maxBound
  have seen := mul_le_mul_of_nonneg_left small.le (Nat.cast_nonneg (α := ℝ) Q.maxDegree)
  have cap := mul_le_mul_of_nonneg_right maxBound (by positivity : 0 ≤ 3.5 * β * d)
  have en : 0 ≤ err d := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have cost := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr size)
    (by positivity : 0 ≤ 5 + 46 * err d)).trans scale
  apply le_of_mul_le_mul_left _ gp
  linarith only [comp, seen, cap, cost, mul_nonneg (mul_pos gp bp).le (sq_nonneg (d : ℝ))]

end
end TotalColoring.Host.Parts

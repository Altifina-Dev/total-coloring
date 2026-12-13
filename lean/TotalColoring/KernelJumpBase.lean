import TotalColoring.BalanceTests
import TotalColoring.Energy

/-! Section 7. Normalize the surviving jump edges by the maximum degree
of the reserved graph before stripping. -/

namespace TotalColoring.Host.Parts

open Finset Reserve Matrix
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L γ : ℝ} {d N j : ℕ}
    (R : P.Rows G L d) (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]

def jumpMatrix : Matrix (P.Vertex G L d) (P.Vertex G L d) ℝ :=
  Matrix.of fun x y => if (P.strip G L d Q).Adj x y then 1 / (Q.maxDegree : ℝ) else 0

def jumpRow (x : P.Vertex G L d) := ∑ y, P.jumpMatrix G Q x y

def jumpMass (i : I) := ∑ x ∈ P.originalPart G L d i, P.jumpRow G Q x

theorem jump_apply (x y) : P.jumpMatrix G Q x y =
    if (P.strip G L d Q).Adj x y then 1 / (Q.maxDegree : ℝ) else 0 := rfl

theorem jump_degree (x) : P.jumpRow G Q x = ((P.strip G L d Q).degree x : ℝ) / Q.maxDegree := by
  let F := P.strip G L d Q
  have eq : univ.filter (F.Adj x) = F.neighborFinset x := by ext y; simp
  change (∑ y, if F.Adj x y then 1 / (Q.maxDegree : ℝ) else 0) = (F.degree x : ℝ) / _
  rw [← sum_filter, eq, sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree,
    ← mul_div_assoc, mul_one]

theorem jump_actual_kernel : StoppedWalk.Kernel (P.jumpMatrix G Q) := by
  constructor
  · intro x y
    rw [P.jump_apply]
    split <;> positivity
  · ext x y
    rw [transpose_apply, P.jump_apply, P.jump_apply, SimpleGraph.adj_comm]
  · intro x
    have sub : (P.strip G L d Q).neighborFinset x ⊆ Q.neighborFinset x :=
      fun y h => (Q.mem_neighborFinset x y).mpr
        (((P.strip G L d Q).mem_neighborFinset x y).mp h).1
    have le := card_le_card sub
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at le
    change P.jumpRow G Q x ≤ 1
    rw [P.jump_degree]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (le.trans (Q.degree_le_maxDegree x))) (by positivity)

theorem jump_positive (x y) : 0 < P.jumpMatrix G Q x y ↔ (P.strip G L d Q).Adj x y := by
  rw [P.jump_apply]
  by_cases e : (P.strip G L d Q).Adj x y
  · have dp : 0 < Q.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨y, (Q.mem_neighborFinset x y).mpr e.1⟩
    have mp := dp.trans_le (Q.degree_le_maxDegree x)
    rw [ite_eq_left e]
    exact iff_of_true (by positivity) e
  · simp [e]

omit [DecidableRel Q.Adj] in
theorem strip_live (sub : Q ≤ P.host G R) (x) (hx : x ∈ P.liveZone G L d) (y) :
    (P.strip G L d Q).Adj x y ↔ Q.Adj x y := by
  have away := (P.mem_liveZone G L d x).mp hx
  have keep := P.aux_away G x away
  refine ⟨fun h => h.1, fun h => ⟨h, keep, ?_⟩⟩
  intro hy
  rcases sub h with base | virtual
  · rcases x with x | p | a <;> rcases y with y | q | b <;> try exact False.elim base
    · exact hy
    change P.peer G p = q at base
    subst q
    exact keep (fun fixed => hy (congrArg P.opposite fixed))
  · obtain ⟨i, u, v, rfl, rfl, _⟩ := virtual
    have paired : P.opposite i ≠ i := by
      rcases v with (a | p | b) | z
      · exact False.elim hy
      · exact hy
      · exact hy
      · exact hy
    exact away i paired (mem_map.mpr ⟨u, mem_univ _, rfl⟩)

theorem jump_live_eq (sub : Q ≤ P.host G R) (x) (hx : x ∈ P.liveZone G L d) :
    P.jumpRow G Q x = (Q.degree x : ℝ) / Q.maxDegree := by
  have eq : (P.strip G L d Q).neighborFinset x = Q.neighborFinset x := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      P.strip_live G R Q sub x hx]
  rw [P.jump_degree, ← SimpleGraph.card_neighborFinset_eq_degree, eq,
    SimpleGraph.card_neighborFinset_eq_degree]

theorem jump_live_regular (sub : Q ≤ P.host G R) {k : ℕ} (reg : Q.IsRegularOfDegree k)
    (pos : 0 < k) (x) (hx : x ∈ P.liveZone G L d) : P.jumpRow G Q x = 1 := by
  let _ : Nonempty (P.Vertex G L d) := ⟨x⟩
  rw [P.jump_live_eq G R Q sub x hx, SimpleGraph.IsRegularOfDegree.maxDegree_eq Q reg, reg x,
    div_self (by positivity)]

variable (jump : Jump (P.host G R) Q (P.lab G R) d N j)
    (share_eq : share j = γ / 4) (big : 80 ≤ γ * d)

include jump share_eq big

theorem jump_bounds (x : P.Vertex G L d) :
    γ * d / 4 - 4 ≤ Q.maxDegree ∧ γ * d / 5 ≤ Q.maxDegree ∧
      (Q.maxDegree : ℝ) ≤ γ * d / 4 := by
  have deg (y) := jump.degree y
  simp only [share_eq, div_mul_eq_mul_div] at deg
  have lo := (deg x).1.trans (Nat.cast_le.mpr (Q.degree_le_maxDegree x))
  have hi := Q.maxDegree_le_of_forall_degree_le ⌊γ * d / 4⌋₊
    (fun y => Nat.le_floor (deg y).2)
  exact ⟨lo, by linarith only [lo, big],
    (Nat.cast_le.mpr hi).trans (Nat.floor_le (by linarith only [big]))⟩

theorem jump_entry (x y) : P.jumpMatrix G Q x y ≤ 5 / (γ * d) := by
  have wide : 0 < γ * d := by linarith only [big]
  have low := (P.jump_bounds G R Q jump share_eq big x).2.1
  have pos : (0 : ℝ) < Q.maxDegree := by linarith only [wide, low]
  rw [P.jump_apply]
  split
  · rw [div_le_div_iff₀ pos wide]
    linarith only [low]
  · exact div_nonneg (by norm_num) wide.le

theorem jump_live (x) (hx : x ∈ P.liveZone G L d) :
    1 - 16 / (γ * d) ≤ P.jumpRow G Q x := by
  have wide : 0 < γ * d := by linarith only [big]
  have bounds := P.jump_bounds G R Q jump share_eq big x
  have pos : (0 : ℝ) < Q.maxDegree := by linarith only [wide, bounds.2.1]
  have low := (jump.degree x).1
  rw [share_eq, div_mul_eq_mul_div] at low
  rw [P.jump_live_eq G R Q jump.sub x hx]
  calc
    _ = (γ * d / 4 - 4) / (γ * d / 4) := by
      rw [sub_div, div_self (div_pos wide (by norm_num)).ne', div_div_eq_mul_div]
      norm_num
    _ ≤ (Q.degree x : ℝ) / (γ * d / 4) :=
      div_le_div_of_nonneg_right low (div_nonneg wide.le (by norm_num))
    _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg _) pos bounds.2.2

end
end TotalColoring.Host.Parts

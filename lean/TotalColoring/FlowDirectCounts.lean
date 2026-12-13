import TotalColoring.FlowDirect
import TotalColoring.ReturnEnergy
import TotalColoring.ReturnThird

/-! Section 7, Step 4. A single-edge transfer visits just its
destination after its start. The assigned misses control both the
probability of a visit and the deterministic number of ends in a core. -/

namespace TotalColoring.Host.Parts.WalkInput

open Finset StoppedWalk Round
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {P : Parts I V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L γ η z s : ℝ} {d N j r : ℕ}
    {R : P.Rows G L d} {Q : SimpleGraph (P.Vertex G L d)} [DecidableRel Q.Adj]
    [DecidableEq (P.Vertex G L d)] (h : P.WalkInput G R Q N j γ η)

section

variable {F : SimpleGraph (P.Vertex G L d)} {B : Oriented.System.Classes F (Fin r)}
    {l : ℝ} {q : ℕ}
    (early : P.Early G R B (triple (P.transition G Q) (P.liveZone G L d)
      (P.exception G Q z) d γ l q) γ s)
    (lp : 0 < l)

include h early lp

theorem direct_count (c : Fin r) (S : Finset (P.Vertex G L d)) :
    (((P.assigned G Q z S).filter (B.free c)).card : ℝ) ≤ 6 * 85^4 := by
  refine le_trans ?_ (h.jump_law.triple_exceptional h.gp lp early.spread c S)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hit, free⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨P.assigned_live G Q z S hit, free, (P.mem_assigned G Q z x S).mp hit⟩

theorem direct_visit (half : d ≤ 2*r) (small : 60 * η ≤ z * γ)
    (c : Fin r) (v : P.Vertex G L d) :
    ∑ x, P.directProb G Q z B c x v ≤ (6 * 85^4) * (10 / (z * γ * d)) := by
  have prod : 0 < z * γ := by linarith only [small, h.eta_pos]
  have nonneg : 0 ≤ 10 / (z * γ * d) :=
    div_nonneg (by norm_num) (mul_nonneg prod.le (Nat.cast_nonneg d))
  by_cases any : ∃ x, 0 < P.directProb G Q z B c x v
  · obtain ⟨x, positive⟩ := any
    obtain ⟨_, _, _, _, _, S, exc, hit⟩ := P.direct_support G Q z B c positive
    have paired := (P.exception_some G Q z exc).2.1
    let T := (P.assigned G Q z S).filter (B.free c)
    have off (y) (_ : y ∈ univ) (miss : y ∉ T) : P.directProb G Q z B c y v = 0 := by
      refine le_antisymm (le_of_not_gt fun pos => miss (mem_filter.mpr ⟨?_, ?_⟩))
        (P.direct_nn G Q z B c y v)
      · exact (P.direct_core_iff G Q z B c pos paired).mp hit
      · exact (P.direct_support G Q z B c pos).2.1
    rw [← sum_subset (subset_univ T) off]
    calc
      _ ≤ ∑ _y ∈ T, 10 / (z * γ * d) := sum_le_sum fun y _ => h.direct_cap early half small c y v
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (h.direct_count early lp c S) nonneg
  · exact (sum_nonpos fun x _ => le_of_not_gt fun pos => any ⟨x, pos⟩).trans
      (mul_nonneg (by norm_num) nonneg)

end

variable {J : Fin r → SimpleGraph (P.Vertex G L d)}
    {B : Oriented.System.Classes (P.unionGraph G J) (Fin r)}
    {w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}
    (a : P.Classes G R Q (P.assignments G Q z) J γ s)
    (early : P.Early G R B w γ s)

include a early

theorem direct_total_eq (S : Finset (P.Vertex G L d)) :
    (∑ c, (((P.assigned G Q z S).filter (B.free c)).card : ℝ)) =
      ∑ x ∈ P.assigned G Q z S, (requests J x : ℝ) := by
  simp only [← sum_boole]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [← a.free_count B early.cover x (P.assigned_live G Q z S hx), Spread.misses, ← sum_boole]

include h

theorem direct_total (zp : 0 < z) (S : Finset (P.Vertex G L d)) :
    (∑ c, (((P.assigned G Q z S).filter (B.free c)).card : ℝ)) ≤
      8 * η * d / z + Restore.allowance d :=
  (direct_total_eq a early S).trans_le (h.assigned_requests a zp S)

theorem direct_total_small {κ : ℝ} (zp : 0 < z) (tiny : 64 * η ≤ κ * z)
    (reserve : Restore.allowance d ≤ κ * d / 8) (S : Finset (P.Vertex G L d)) :
    (∑ c, (((P.assigned G Q z S).filter (B.free c)).card : ℝ)) ≤ κ * d / 4 := by
  have bound : 8 * η * d / z ≤ κ * d / 8 := by
    rw [div_le_iff₀ zp]
    linarith only [mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg d)]
  linarith only [h.direct_total a early zp S, bound, reserve]

variable (half : d ≤ 2*r) (small : 60 * η ≤ z * γ)

include half small

theorem direct_oriented (u v : P.Vertex G L d) :
    ∑ c, P.directProb G Q z B c u v ≤ Restore.allowance d * (10 / (z * γ * d)) := by
  let T := univ.filter fun c => u ∈ P.liveZone G L d ∧ B.free c u
  have prod : 0 < z * γ := by linarith only [small, h.eta_pos]
  have count : (T.card : ℝ) ≤ Restore.allowance d := by
    by_cases live : u ∈ P.liveZone G L d
    · have eq : T = univ.filter fun c => B.free c u := by simp [T, live]
      rw [eq]
      change (Spread.misses B u : ℝ) ≤ _
      rw [a.free_count B early.cover u live]
      exact a.misses u
    · simp [T, live, Restore.allowance, Real.rpow_nonneg]
  have off (c) (_ : c ∈ univ) (miss : c ∉ T) : P.directProb G Q z B c u v = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (P.direct_nn G Q z B c u v)
    intro pos
    obtain ⟨live, free, _⟩ := P.direct_support G Q z B c pos
    exact miss (mem_filter.mpr ⟨mem_univ _, live, free⟩)
  rw [← sum_subset (subset_univ T) off]
  calc
    _ ≤ ∑ _c ∈ T, 10 / (z * γ * d) := sum_le_sum fun c _ => h.direct_cap early half small c u v
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right count
        (div_nonneg (by norm_num) (mul_nonneg prod.le (Nat.cast_nonneg d)))

theorem direct_insert (u v : P.Vertex G L d) :
    ∑ c, (P.directProb G Q z B c u v + P.directProb G Q z B c v u) ≤
      2 * Restore.allowance d * (10 / (z * γ * d)) := by
  rw [sum_add_distrib, two_mul, add_mul]
  exact add_le_add (h.direct_oriented a early half small u v)
    (h.direct_oriented a early half small v u)

end TotalColoring.Host.Parts.WalkInput

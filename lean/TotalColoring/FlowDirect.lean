import TotalColoring.ReturnExceptional

/-! Section 7, Step 3. At an exceptional miss choose uniformly
among actual reserved edges into free vertices of the assigned core.
Rows at all other starting vertices are zero. -/

namespace TotalColoring.Host.Parts

open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] (P : Parts I V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} {d r : ℕ}
    (Q : SimpleGraph (P.Vertex G L d)) [DecidableRel Q.Adj]
    [DecidableEq (P.Vertex G L d)] (z : ℝ)
    {F : SimpleGraph (P.Vertex G L d)} (B : Oriented.System.Classes F (Fin r))

def directChoices (c : Fin r) (x : P.Vertex G L d) :=
  univ.filter fun y => B.free c x ∧ (P.strip G L d Q).Adj x y ∧ B.free c y ∧
    ∃ S, P.exception G Q z x = some S ∧ y ∈ S

def directProb (c : Fin r) (x y : P.Vertex G L d) : ℝ :=
  if y ∈ P.directChoices G Q z B c x then 1 / ((P.directChoices G Q z B c x).card : ℝ)
  else 0

theorem mem_directChoices (c : Fin r) (x y : P.Vertex G L d) :
    y ∈ P.directChoices G Q z B c x ↔ B.free c x ∧ (P.strip G L d Q).Adj x y ∧
      B.free c y ∧ ∃ S, P.exception G Q z x = some S ∧ y ∈ S := by
  rw [directChoices, mem_filter, and_iff_right (mem_univ _)]

theorem direct_nn (c : Fin r) (x y : P.Vertex G L d) : 0 ≤ P.directProb G Q z B c x y := by
  unfold directProb
  split <;> positivity

theorem direct_pos (c : Fin r) (x y : P.Vertex G L d) :
    0 < P.directProb G Q z B c x y ↔ y ∈ P.directChoices G Q z B c x := by
  unfold directProb
  split
  next hy =>
    have pos := card_pos.mpr (show (P.directChoices G Q z B c x).Nonempty from ⟨y, hy⟩)
    exact iff_of_true (by positivity) hy
  next hy => exact iff_of_false (lt_irrefl _) hy

theorem direct_support (c : Fin r) {x y : P.Vertex G L d}
    (positive : 0 < P.directProb G Q z B c x y) :
    x ∈ P.liveZone G L d ∧ B.free c x ∧ (P.strip G L d Q).Adj x y ∧
      y ∉ P.liveZone G L d ∧ B.free c y ∧
      ∃ S, P.exception G Q z x = some S ∧ y ∈ S := by
  obtain ⟨start, edge, free, S, exc, hit⟩ := (P.mem_directChoices G Q z B c x y).mp
    ((P.direct_pos G Q z B c x y).mp positive)
  obtain ⟨live, paired, _⟩ := P.exception_some G Q z exc
  exact ⟨live, start, edge, fun inside => P.liveZone_outside G L d y inside S paired hit,
    free, S, exc, hit⟩

theorem direct_core_iff (c : Fin r) {x y : P.Vertex G L d}
    (positive : 0 < P.directProb G Q z B c x y)
    {S : Finset (P.Vertex G L d)} (hs : S ∈ P.pairedCores G L d) :
    y ∈ S ↔ x ∈ P.assigned G Q z S := by
  obtain ⟨_, _, _, _, _, T, exc, hit⟩ := P.direct_support G Q z B c positive
  have ht := (P.exception_some G Q z exc).2.1
  rw [P.mem_assigned, exc, Option.some.injEq]
  exact ⟨fun hy => by_contra fun ne =>
    disjoint_left.mp ((P.grouping G L d).cores T ht S hs ne) hit hy,
    fun eq => eq ▸ hit⟩

namespace WalkInput

variable {P G Q z B} {R : P.Rows G L d} {N j : ℕ} {γ η s : ℝ}
    {w : Fin 3 → P.Vertex G L d → P.Vertex G L d → ℝ}
    (h : P.WalkInput G R Q N j γ η)

include h

omit [DecidableEq (P.Vertex G L d)] in
theorem direct_degree (x : P.Vertex G L d) :
    γ * d / 5 ≤ Q.maxDegree ∧ (0:ℝ) < Q.maxDegree := by
  have low := (P.jump_bounds G R Q h.jump h.share_eq h.eighty x).2.1
  exact ⟨low, lt_of_lt_of_le (by linarith only [h.big]) low⟩

theorem direct_neighbors {x : P.Vertex G L d} {S : Finset (P.Vertex G L d)}
    (exc : P.exception G Q z x = some S) :
    z * Q.maxDegree < ((S.filter ((P.strip G L d Q).Adj x)).card : ℝ) := by
  obtain ⟨live, _, gt⟩ := P.exception_some G Q z exc
  rw [← lt_div_iff₀ (h.direct_degree x).2]
  refine gt.trans_eq ?_
  calc
    _ = ∑ y ∈ S, if (P.strip G L d Q).Adj x y then 1 / (Q.maxDegree : ℝ) else 0 := by
      apply sum_congr rfl
      intro y _
      rw [transition, Matrix.add_apply, P.extra_live G Q live, add_zero, P.jump_apply]
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

variable (early : P.Early G R B w γ s) (half : d ≤ 2*r) (small : 60 * η ≤ z * γ)

include early half

theorem core_occupied (c : Fin r) (S : Finset (P.Vertex G L d)) (hs : S ∈ P.pairedCores G L d) :
    B.count c S ≤ 6 * η * d := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hs
  have left := h.sizes.occupied early half c i.val i.property
  have right := h.sizes.occupied early half c _ (P.inv.injective.ne i.property)
  rw [Oriented.System.Classes.count, originalCore, filter_union]
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  unfold Oriented.System.Classes.count at left right
  linarith only [left, right]

include small

theorem direct_size (c : Fin r) {x : P.Vertex G L d} {S : Finset (P.Vertex G L d)}
    (free : B.free c x) (exc : P.exception G Q z x = some S) :
    z * Q.maxDegree / 2 ≤ ((P.directChoices G Q z B c x).card : ℝ) := by
  have sub : S.filter ((P.strip G L d Q).Adj x) ⊆
      P.directChoices G Q z B c x ∪ S.filter (fun y => ¬ B.free c y) := by
    intro y hy
    obtain ⟨hit, edge⟩ := mem_filter.mp hy
    by_cases fy : B.free c y
    · exact mem_union_left _ ((P.mem_directChoices G Q z B c x y).mpr
        ⟨free, edge, fy, S, exc, hit⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hit, fy⟩)
  have total := (Nat.cast_le (α := ℝ)).mpr ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at total
  have occ := h.core_occupied early half c S (P.exception_some G Q z exc).2.1
  unfold Oriented.System.Classes.count at occ
  have zp := pos_of_mul_pos_left (show 0 < z * γ by linarith only [small, h.eta_pos]) h.gp.le
  linarith only [total, occ, h.direct_neighbors exc,
    mul_le_mul_of_nonneg_right small (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_left (h.direct_degree x).1 zp.le]

theorem direct_sum (c : Fin r) {x : P.Vertex G L d} {S : Finset (P.Vertex G L d)}
    (free : B.free c x) (exc : P.exception G Q z x = some S) :
    ∑ y, P.directProb G Q z B c x y = 1 := by
  have zp := pos_of_mul_pos_left (show 0 < z * γ by linarith only [small, h.eta_pos]) h.gp.le
  have pos := (div_pos (mul_pos zp (h.direct_degree x).2) (by norm_num : (0:ℝ) < 2)).trans_le
    (h.direct_size early half small c free exc)
  simp only [directProb, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rw [← mul_div_assoc, mul_one, div_self pos.ne']

theorem direct_cap (c : Fin r) (x y : P.Vertex G L d) :
    P.directProb G Q z B c x y ≤ 10 / (z * γ * d) := by
  have prod : 0 < z * γ := by linarith only [small, h.eta_pos]
  have zp := pos_of_mul_pos_left prod h.gp.le
  have den := mul_pos prod (Nat.cast_pos.mpr h.ready.pos)
  unfold directProb
  split
  next hit =>
    obtain ⟨free, _, _, S, exc, _⟩ := (P.mem_directChoices G Q z B c x y).mp hit
    have pos := card_pos.mpr (show (P.directChoices G Q z B c x).Nonempty from ⟨y, hit⟩)
    rw [div_le_div_iff₀ (by positivity) den]
    linarith only [h.direct_size early half small c free exc,
      mul_le_mul_of_nonneg_left (h.direct_degree x).1 zp.le]
  · exact div_nonneg (by norm_num) den.le

end WalkInput
end
end TotalColoring.Host.Parts

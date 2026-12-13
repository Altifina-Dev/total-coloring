import TotalColoring.SelectionLocalSource

/-!
# Deterministic supports of requirements on path histories

A requirement that reads the histories of a set of paths depends on
the records within conflict distance twice the number of rounds.
Bounds on the number of paths read, the number of readers per path
and the conflict degree give a bound on the dependency degree.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {I P A : Type*}

def readers (all : Finset I) (U : I → Finset P) [DecidableEq P] (p : P) :=
  all.filter (fun i => p ∈ U i)

theorem dependency_size [DecidableEq I] [DecidableEq P] (all : Finset I)
    (U : I → Finset P) {q : ℕ} (bound : ∀ p, (readers all U p).card ≤ q) (i : I) :
    (Source.dependencies all U i).card ≤ (U i).card * q := by
  have sub : Source.dependencies all U i ⊆ (U i).biUnion (readers all U) := by
    intro j hj
    obtain ⟨h, overlap⟩ := mem_filter.mp hj
    obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.mp overlap
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨(mem_erase.mp h).2, hp'⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  simpa only [sum_const, smul_eq_mul] using
    sum_le_sum (s := U i) (fun p _ => bound p)

namespace Schedule

variable (S : Schedule P A)

def Reads (n : ℕ) (U : Finset P) (E : (P → A) → Prop) : Prop :=
  ∀ x y, (∀ p ∈ U, x p = y p ∧ (∀ j ≤ n, S.selected j x p ↔ S.selected j y p) ∧
    ∀ j < n, S.attempt (S.selected j) j x p ↔ S.attempt (S.selected j) j y p) →
    (E x ↔ E y)

variable [Fintype P]

open scoped Classical in
def ball (n : ℕ) (U : Finset P) := univ.filter (S.near (fun _ => True) n U)

theorem mem_ball {n : ℕ} {U : Finset P} {p : P} :
    p ∈ S.ball n U ↔ ∃ q ∈ U, Link S.adj (fun _ => True) n q p := by
  classical
  simp only [ball, mem_filter, mem_univ, true_and, near]

theorem reads_depends (n : ℕ) (U : Finset P) (E : (P → A) → Prop) (h : S.Reads n U E) :
    Depends (S.ball (2 * n) U) E := by
  intro x y he
  apply h
  intro p hp
  have ha (k : ℕ) (hk : k ≤ 2 * n) : S.Agree (fun _ => True) k x y p := by
    intro q hq
    apply he
    apply S.mem_ball.mpr
    refine ⟨p, hp, ?_⟩
    simpa only [Nat.add_sub_of_le hk] using hq.grow (2 * n - k)
  have hc : S.Covers (fun _ => True) x y := fun _ _ => trivial
  exact ⟨he p (S.mem_ball.mpr ⟨p, hp, .here trivial⟩),
    fun j hj => S.selected_local j _ x y hc p (ha _ (by omega)),
    fun j hj => S.attempt_local (S.selected_local j) j _ x y hc p (ha _ (by omega))⟩

variable [DecidableEq P] {d : ℕ} (degree : ∀ p, (S.adj p).card ≤ d)

include degree in
theorem ball_size (n : ℕ) (U : Finset P) :
    (S.ball n U).card ≤ U.card * (d + 1) ^ n := by
  induction n generalizing U with
  | zero =>
    rw [pow_zero, mul_one]
    apply card_le_card
    intro p hp
    obtain ⟨q, hq, h⟩ := S.mem_ball.mp hp
    cases h with
    | here _ => exact hq
  | succ n ih =>
    let W := U ∪ U.biUnion S.adj
    have sub : S.ball (n + 1) U ⊆ S.ball n W := by
      intro p hp
      obtain ⟨q, hq, h⟩ := S.mem_ball.mp hp
      apply S.mem_ball.mpr
      cases h with
      | here _ => exact ⟨_, mem_union_left _ hq, .here trivial⟩
      | step _ ha hh =>
        exact ⟨_, mem_union_right _ (mem_biUnion.mpr ⟨q, hq, ha⟩), hh⟩
    have hw : W.card ≤ U.card * (d + 1) := by
      have hb : (U.biUnion S.adj).card ≤ U.card * d := by
        refine card_biUnion_le.trans ?_
        simpa only [sum_const, smul_eq_mul] using sum_le_sum (s := U) (fun p _ => degree p)
      rw [mul_add, mul_one, add_comm]
      exact (card_union_le _ _).trans (Nat.add_le_add_left hb _)
    refine ((card_le_card sub).trans (ih W)).trans ?_
    rw [pow_succ', ← mul_assoc]
    exact Nat.mul_le_mul_right _ hw

include degree in
theorem readers_size [DecidableEq I] (all : Finset I) (U : I → Finset P) {q : ℕ}
    (cap : ∀ p, (readers all U p).card ≤ q) (n : ℕ) (p : P) :
    (readers all (fun i => S.ball n (U i)) p).card ≤ (d + 1) ^ n * q := by
  have sub : readers all (fun i => S.ball n (U i)) p ⊆
      (S.ball n {p}).biUnion (readers all U) := by
    intro i hi
    obtain ⟨hi, h⟩ := mem_filter.mp hi
    obtain ⟨z, hz, hlink⟩ := S.mem_ball.mp h
    exact mem_biUnion.mpr ⟨z, S.mem_ball.mpr
      ⟨p, mem_singleton_self _, hlink.reverse S.symm⟩, mem_filter.mpr ⟨hi, hz⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  have h := S.ball_size degree n {p}
  rw [card_singleton, one_mul] at h
  refine le_trans ?_ (Nat.mul_le_mul_right q h)
  simpa only [sum_const, smul_eq_mul] using
    sum_le_sum (s := S.ball n {p}) (fun z _ => cap z)

include degree in
theorem dependency_bound [DecidableEq I] (all : Finset I) (U : I → Finset P) {r q : ℕ}
    (size : ∀ i ∈ all, (U i).card ≤ r) (cap : ∀ p, (readers all U p).card ≤ q)
    (n : ℕ) (i : I) (hi : i ∈ all) :
    (Source.dependencies all (fun j => S.ball (2 * n) (U j)) i).card ≤
      r * (d + 1) ^ (2 * n) * ((d + 1) ^ (2 * n) * q) := by
  refine (dependency_size all _ (S.readers_size degree all U cap (2 * n)) i).trans ?_
  exact Nat.mul_le_mul_right _ ((S.ball_size degree _ _).trans (Nat.mul_le_mul_right _ (size i hi)))

end Schedule

end

end TotalColoring.Selection

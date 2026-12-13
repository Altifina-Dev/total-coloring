import TotalColoring.SelectionLocalChains

/-!
# Number of positive-weight routes through a vertex

All positive routes start in S. Restrict both kernels to a common
closed set containing S. Symmetry is preserved there, and a row cap B
on each kernel gives at most 2B choices at every step. This allows
arbitrary kernels on isolated vertices outside the closed set.
-/

namespace TotalColoring.Oriented.System

open Finset StoppedWalk
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] {S : Finset V}
  {n : ℕ} {T τ : ℝ} (D : System C S n T τ)

def steps (j : C) (x : V) :=
  (univ.filter fun y => 0 < D.M j x y) ∪
    (univ.filter fun y => 0 < damped (D.R j) (D.K j) D.σ D.t x y)

theorem mem_steps {j : C} {x y : V} :
    y ∈ D.steps j x ↔ 0 < D.M j x y ∨ 0 < damped (D.R j) (D.K j) D.σ D.t x y := by
  simp [steps]

theorem steps_symm (j : C) (x y : V) (h : y ∈ D.steps j x) : x ∈ D.steps j y := by
  have hm : D.M j y x = D.M j x y :=
    congrArg (fun M : Matrix V V ℝ => M x y) (D.kernels j).match_sym
  have hj : damped (D.R j) (D.K j) D.σ D.t y x = damped (D.R j) (D.K j) D.σ D.t x y :=
    congrArg (fun M : Matrix V V ℝ => M x y) (D.kernels j).jump_sym
  rw [D.mem_steps, hm, hj]
  exact D.mem_steps.mp h

/-- The active set contains every starting point and is closed under
positive matching steps and positive damped jumps. -/
def RowSupport (B : ℕ) : Prop :=
  ∃ A : Finset V, S ⊆ A ∧ (∀ j, ∀ x ∈ A, D.steps j x ⊆ A) ∧
    (∀ j, ∀ x ∈ A, (univ.filter fun y => 0 < D.M j x y).card ≤ B) ∧
    (∀ j, ∀ x ∈ A, (univ.filter fun y => 0 < damped (D.R j) (D.K j) D.σ D.t x y).card ≤ B)

private def stepsOn (A : Finset V) (j : C) (x : V) :=
  if x ∈ A then D.steps j x else ∅

variable {A : Finset V} {j : C}

private theorem on_symm (closed : ∀ x ∈ A, D.steps j x ⊆ A)
    (x y : V) (h : y ∈ D.stepsOn A j x) : x ∈ D.stepsOn A j y := by
  by_cases hx : x ∈ A
  · rw [stepsOn, ite_eq_left hx] at h
    rw [stepsOn, ite_eq_left (closed x hx h)]
    exact D.steps_symm j x y h
  simp [stepsOn, hx] at h

private theorem alternating_chain (closed : ∀ x ∈ A, D.steps j x ⊆ A) {x y : V} {s : List V}
    (alt : Alternates (D.M j) (damped (D.R j) (D.K j) D.σ D.t) x y s) (hx : x ∈ A) :
    ∃ t, s = x :: t ∧ s.IsChain (fun u v => v ∈ D.stepsOn A j u) := by
  induction alt with
  | last h =>
    refine ⟨_, rfl, List.isChain_pair.mpr ?_⟩
    rw [stepsOn, ite_eq_left hx]
    exact D.mem_steps.mpr (.inl h)
  | step h g _ ih =>
    have edge := D.mem_steps.mpr (.inl h)
    have jump := D.mem_steps.mpr (.inr g)
    have mid := closed _ hx edge
    obtain ⟨t, rfl, chain⟩ := ih (closed _ mid jump)
    refine ⟨_, rfl, .cons_cons ?_ (.cons_cons ?_ chain)⟩
    · rwa [stepsOn, ite_eq_left hx]
    · rwa [stepsOn, ite_eq_left mid]

private theorem list_through (sub : S ⊆ A) {q : Trial V C n}
    (closed : ∀ x ∈ A, D.steps q.1 x ⊆ A) (pos : 0 < full S D.weights q)
    {x : V} (hit : x ∈ visits q) :
    routeList q ∈ throughLists (D.stepsOn A q.1) (2 * n + 3) x := by
  have start : q.2.1 ∈ S := by
    unfold full at pos
    split at pos
    next keep => exact keep.1
    exact (lt_irrefl _ pos).elim
  obtain ⟨_, _, chain⟩ := D.alternating_chain closed (D.valid q pos).2.1 (sub start)
  exact mem_throughLists _ (D.on_symm closed) (List.mem_toFinset.mp hit)
    (routeList_length q) chain

def routeCap (n B : ℕ) := (2 * n + 4) * (2 * B + 1) ^ (2 * n + 3)

/-- One colour and one physical vertex. -/
theorem through_card {B : ℕ} (support : D.RowSupport B) (j : C) (x : V)
    (P : Finset (Trial V C n))
    (valid : ∀ q ∈ P, 0 < full S D.weights q ∧ q.1 = j ∧ x ∈ visits q) :
    P.card ≤ routeCap n B := by
  obtain ⟨A, sub, closed, matching, jumps⟩ := support
  have size (u) : (D.stepsOn A j u).card ≤ 2 * B := by
    by_cases hu : u ∈ A
    · rw [stepsOn, ite_eq_left hu, two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add (matching j u hu) (jumps j u hu))
    simp [stepsOn, hu]
  refine le_trans (card_le_card_of_injOn routeList ?_ ?_)
    (throughLists_bound (D.stepsOn A j) size (2 * n + 3) x)
  · intro q hq
    obtain ⟨pos, rfl, hit⟩ := valid q hq
    exact D.list_through sub (closed _) pos hit
  · intro q hq r hr
    exact routeList_unique ((valid q hq).2.1.trans (valid r hr).2.1.symm)

variable [Fintype C]

/-- Every colour together. -/
theorem visit_card {B : ℕ} (support : D.RowSupport B) (x : V)
    (P : Finset (Trial V C n)) (valid : ∀ q ∈ P, 0 < full S D.weights q ∧ x ∈ visits q) :
    P.card ≤ Fintype.card C * routeCap n B := by
  classical
  let F (j : C) := P.filter (fun q => q.1 = j)
  have sub : P ⊆ univ.biUnion F :=
    fun q hq => mem_biUnion.mpr ⟨q.1, mem_univ _, mem_filter.mpr ⟨hq, rfl⟩⟩
  have size (j : C) : (F j).card ≤ routeCap n B := by
    refine D.through_card support j x _ ?_
    intro q hq
    obtain ⟨hp, hj⟩ := mem_filter.mp hq
    exact ⟨(valid q hp).1, hj, (valid q hp).2⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  simpa only [sum_const, smul_eq_mul, card_univ] using sum_le_sum (s := univ) (fun j _ => size j)

variable [DecidableEq C]

/-- Specialization to the fixed-colour tests from the load estimates. -/
theorem through_test_card {B : ℕ} (support : D.RowSupport B) (j : C) (x : V) :
    ((testsAt n j (through x)).filter (fun q => 0 < full S D.weights q)).card ≤ routeCap n B := by
  classical
  refine D.through_card support j x _ ?_
  intro q hq
  obtain ⟨ht, pos⟩ := mem_filter.mp hq
  obtain ⟨_, eq, hit⟩ := mem_filter.mp ht
  exact ⟨pos, eq, List.mem_toFinset.mpr hit⟩

end
end TotalColoring.Oriented.System

import TotalColoring.ExtractionCover

/-!
# Choosing the scales for a prescribed sequence of degree allowances

Fix the order scale `L` and the desired precision `ε` (the paper takes
`ε = 1/s`). Given a positive degree allowance for every large type, choose
the thresholds backwards. At the current threshold fix the odd length and
type first. Only the preceding threshold and the final initial deficit then
need to be small enough to respect the allowance for that type.

This construction gives existence of the scales. It does not prescribe
the particular recursively defined values in the paper.
-/

namespace TotalColoring.Extraction

open SimpleGraph Finset
open scoped Classical

noncomputable section

/-- A possible large-core type at one stage. -/
structure TypeChoice (L ε s : ℝ) (ℓ j : ℕ) : Prop where
  odd : Odd ℓ
  minimum : 3 ≤ ℓ
  length : 16 * L / s + 3 ≤ ℓ
  type : ℓ ≤ j
  margin : 1 / (j : ℝ) ≤ ε / 2
  coefficient : 1 / (j : ℝ) ≤ (s / (200 * L ^ 2)) ^ (ℓ - 1)

/-- The degree and order errors allowed by the choices at one stage. -/
structure Calibrated (L ε : ℝ) (α : ℕ → ℝ) (σ : ℕ → ℝ) (r : ℝ) (i J : ℕ) : Prop where
  accuracy : L * errorAt L r σ i ≤ ε / 2
  choice : ∃ ℓ j, j ≤ J ∧ TypeChoice L ε (σ i) ℓ j ∧ errorAt L r σ i ≤ α j

variable {L ε s : ℝ} {α : ℕ → ℝ}

theorem choose_type (hl : 1 ≤ L) (εpos : 0 < ε) (hs : 0 < s) :
    ∃ ℓ j, TypeChoice L ε s ℓ j := by
  have lp : 0 < L := by linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (16 * L / s + 3)
  let ℓ := 2 * k + 1
  have time : 16 * L / s + 3 ≤ ℓ := by
    unfold ℓ
    push_cast
    linarith only [hk, show 0 ≤ (k : ℝ) by positivity]
  have three : 3 ≤ ℓ := by
    have le : (3 : ℝ) ≤ ℓ := by linarith only [time, show 0 ≤ 16 * L / s by positivity]
    exact_mod_cast le
  let c := (s / (200 * L ^ 2)) ^ (ℓ - 1)
  have cp : 0 < c := by unfold c; positivity
  obtain ⟨j, hj⟩ := exists_nat_ge (max (ℓ : ℝ) (max (1 / (ε / 2)) (1 / c)))
  obtain ⟨type, lim⟩ := max_le_iff.mp hj
  have high : ℓ ≤ j := by exact_mod_cast type
  have jp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  refine ⟨ℓ, j, ⟨k, rfl⟩, three, time, high, ?_, ?_⟩
  · rw [div_le_iff₀ jp, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (max_le_iff.mp lim).1
  · rw [div_le_iff₀ jp, mul_comm]
    exact (div_le_iff₀ cp).mp (max_le_iff.mp lim).2

/-- The preceding threshold can be chosen after the current type. The
same estimates hold if the predecessor is replaced by zero at stage one. -/
private theorem predecessor (hl : 1 ≤ L) (εpos : 0 < ε)
    (positive : ∀ j, 3 ≤ j → 0 < α j) (hs : 0 < s) :
    ∃ (prev R : ℝ) (ℓ j : ℕ), 0 < prev ∧ prev ≤ 1 / 10 ∧ 0 < R ∧
      TypeChoice L ε s ℓ j ∧ ∀ u, 0 ≤ u → u ≤ prev →
        1100000 * L ^ 4 * u ≤ s ^ 2 ∧
        ∀ r, 0 < r → r ≤ R →
          L * (2 * L * r + 505 * L ^ 2 * Real.sqrt u) ≤ ε / 2 ∧
          2 * L * r + 505 * L ^ 2 * Real.sqrt u ≤ α j := by
  obtain ⟨ℓ, j, ty⟩ := choose_type hl εpos hs
  have lp : 0 < L := by linarith
  have ap := positive j (ty.minimum.trans ty.type)
  let e := min (ε / (2 * L)) (α j)
  have ep : 0 < e := by unfold e; positivity
  let prev := min (1 / 10 : ℝ) (min (s ^ 2 / (1100000 * L ^ 4)) ((e / (1010 * L ^ 2)) ^ 2))
  refine ⟨prev, e / (4 * L), ℓ, j, by unfold prev; positivity, min_le_left _ _,
    by positivity, ty, ?_⟩
  intro u up small
  have sep := small.trans ((min_le_right _ _).trans (min_le_left _ _))
  have sq := small.trans ((min_le_right _ _).trans (min_le_right _ _))
  constructor
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp sep
  intro r _ rp
  have root : Real.sqrt u ≤ e / (1010 * L ^ 2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt up]
    exact sq
  have total : 2 * L * r + 505 * L ^ 2 * Real.sqrt u ≤ e := by
    linarith only [(le_div_iff₀ (by positivity)).mp root, (le_div_iff₀ (by positivity)).mp rp]
  refine ⟨?_, total.trans (min_le_right _ _)⟩
  have left : 2 * L * r + 505 * L ^ 2 * Real.sqrt u ≤ ε / (2 * L) :=
    total.trans (min_le_left _ _)
  linarith only [(le_div_iff₀ (by positivity)).mp left]

private def GoodAt (L ε : ℝ) (α : ℕ → ℝ) (σ : ℕ → ℝ) (i : ℕ) (R : ℝ) (J : ℕ) : Prop :=
  0 < σ i ∧ σ i ≤ 1 / 10 ∧ 1100000 * L ^ 4 * σ (i - 1) ≤ σ i ^ 2 ∧
  ∀ r, 0 < r → r ≤ R → Calibrated L ε α σ r i J

private theorem top_stage {u R : ℝ} {ℓ j i J : ℕ} {σ : ℕ → ℝ}
    (hs : 0 < s) (small : s ≤ 1 / 10)
    (ty : TypeChoice L ε s ℓ j) (high : j ≤ J)
    (prev : σ (i - 1) = u) (last : σ i = s)
    (sep : 1100000 * L ^ 4 * u ≤ s ^ 2)
    (est : ∀ r, 0 < r → r ≤ R →
      L * (2 * L * r + 505 * L ^ 2 * Real.sqrt u) ≤ ε / 2 ∧
      2 * L * r + 505 * L ^ 2 * Real.sqrt u ≤ α j) :
    GoodAt L ε α σ i R J := by
  refine ⟨last.symm ▸ hs, last.symm ▸ small, by rw [prev, last]; exact sep, ?_⟩
  intro r hr hr'
  obtain ⟨acc, tol⟩ := est r hr hr'
  have err : errorAt L r σ i = 2 * L * r + 505 * L ^ 2 * Real.sqrt u := by
    rw [errorAt, lossAt, prev]
  exact ⟨by rw [err]; exact acc, ℓ, j, high, last.symm ▸ ty, by rw [err]; exact tol⟩

private theorem backward (hl : 1 ≤ L) (εpos : 0 < ε)
    (positive : ∀ j, 3 ≤ j → 0 < α j) (n : ℕ) (hs : 0 < s) (small : s ≤ 1 / 10) :
    ∃ (σ : ℕ → ℝ) (R : ℝ) (J : ℕ), σ 0 = 0 ∧ σ (n + 1) = s ∧ 0 < R ∧
      ∀ i, 1 ≤ i → i ≤ n + 1 → GoodAt L ε α σ i R J := by
  induction n generalizing s with
  | zero =>
    obtain ⟨u, R, ℓ, j, up, _, rp, ty, test⟩ := predecessor hl εpos positive hs
    let σ := fun i : ℕ => if i = 1 then s else 0
    refine ⟨σ, R, j, by simp [σ], by simp [σ], rp, ?_⟩
    intro i hi endi
    have eq : i = 1 := by omega
    subst i
    obtain ⟨sep, est⟩ := test 0 le_rfl up.le
    exact top_stage hs small ty le_rfl (by simp [σ]) (by simp [σ]) sep est
  | succ n ih =>
    obtain ⟨u, R, ℓ, j, up, cap, rp, ty, test⟩ := predecessor hl εpos positive hs
    obtain ⟨τ, B, k, zero, last, bp, valid⟩ := ih up cap
    let σ := fun i : ℕ => if i = n + 2 then s else τ i
    refine ⟨σ, min R B, max j k, by simp [σ, zero], by simp [σ], lt_min rp bp, ?_⟩
    intro i hi endi
    by_cases atEnd : i = n + 2
    · subst i
      obtain ⟨sep, est⟩ := test u up.le le_rfl
      refine top_stage (u := u) hs small ty (le_max_left _ _) ?_ ?_ sep ?_
      · simp [σ, last]
      · simp [σ]
      · exact fun r hr hr' => est r hr (hr'.trans (min_le_left _ _))
    · have old : σ i = τ i := by simp [σ, atEnd]
      have prior : σ (i - 1) = τ (i - 1) := by simp [σ, show i - 1 ≠ n + 2 by omega]
      obtain ⟨pos, cap', sep, spec⟩ := valid i hi (by omega)
      refine ⟨by rw [old]; exact pos, by rw [old]; exact cap', by rw [old, prior]; exact sep, ?_⟩
      intro r hr hr'
      obtain ⟨acc, m, l, top, ok, tol⟩ := spec r hr (hr'.trans (min_le_right _ _))
      have err : errorAt L r σ i = errorAt L r τ i := by
        simp only [errorAt, lossAt, prior]
      exact ⟨by rw [err]; exact acc, m, l, top.trans (le_max_right _ _),
        by rw [old]; exact ok, by rw [err]; exact tol⟩

/-- All choices precede the graph and its degree. A smaller positive
initial square root of the deficit also satisfies the same bounds. -/
theorem finite_type_scales (hl : 1 ≤ L) (εpos : 0 < ε)
    (positive : ∀ j, 3 ≤ j → 0 < α j) :
    ∃ (K J : ℕ) (σ : ℕ → ℝ) (R : ℝ), 0 < R ∧ Hierarchy L σ K ∧
      ∀ r, 0 < r → r ≤ R → L * r ≤ 1 / 40 ∧
      ∀ i, 1 ≤ i → i ≤ K → Calibrated L ε α σ r i J := by
  let K := ⌊6 * L⌋₊
  have lp : 0 < L := by linarith
  have lower : (K : ℝ) ≤ 6 * L := Nat.floor_le (by positivity)
  have upper : 6 * L < K + 1 := Nat.lt_floor_add_one _
  have kp : 0 < K := by
    by_contra! h
    have eq : K = 0 := by omega
    rw [eq, Nat.cast_zero] at upper
    linarith only [hl, upper]
  obtain ⟨σ, B, J, zero, _, bp, good⟩ :=
    backward hl εpos positive (K - 1) (s := 1 / 10) (by norm_num) le_rfl
  rw [Nat.sub_add_cancel kp] at good
  refine ⟨K, J, σ, min B (1 / (40 * L)), by positivity, ?_, ?_⟩
  · exact ⟨hl, lower, upper, zero, fun i hi hk => (good i hi hk).1,
      fun i hi hk => (good i hi hk).2.1, fun i hi hk => (good i (by omega) hk).2.2.1⟩
  · intro r hr hr'
    obtain ⟨bound, small⟩ := le_min_iff.mp hr'
    refine ⟨?_, fun i hi hk => (good i hi hk).2.2.2 r hr bound⟩
    linarith only [(le_div_iff₀ (by positivity)).mp small]

end

end TotalColoring.Extraction

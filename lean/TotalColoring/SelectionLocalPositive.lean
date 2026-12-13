import TotalColoring.SelectionLocalChecks

/-!
# Restricting local dependence to positive-weight paths

At a path of weight zero the trial bits are false almost surely.
The thinning coins are deterministic too. Fixing those records
pointwise therefore preserves all event probabilities, including
events that inspect the entire history of the deleted paths.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {P A : Type*}

namespace Schedule

variable [DecidableEq P] (S : Schedule P A) (W : Finset P)

/-- A schedule used only to count balls in the induced conflict graph. -/
def induced : Schedule P A where
  adj p := if p ∈ W then S.adj p ∩ W else ∅
  symm p q h := by
    split at h
    · rename_i hp
      obtain ⟨ha, hq⟩ := mem_inter.mp h
      rw [ite_eq_left hq]
      exact mem_inter.mpr ⟨S.symm _ _ ha, hp⟩
    · exact (notMem_empty _ h).elim
  opened := S.opened
  trial := S.trial
  coin := S.coin
  success := S.success
  available _ _ _ := True
  local_rule _ _ _ _ _ _ := Iff.rfl

theorem induced_degree {d : ℕ} (bound : ∀ p ∈ W, (S.adj p ∩ W).card ≤ d) (p : P) :
    ((S.induced W).adj p).card ≤ d := by
  by_cases hp : p ∈ W
  · simpa only [induced, ite_eq_left hp] using bound p hp
  · simp [induced, hp]

theorem induced_link {n : ℕ} {p q : P} (h : Link S.adj (· ∈ W) n p q) :
    Link (S.induced W).adj (fun _ => True) n p q := by
  induction h with
  | here _ => exact .here trivial
  | step hp he ht ih =>
    refine .step trivial ?_ ih
    simp only [induced, ite_eq_left hp]
    exact mem_inter.mpr ⟨he, ht.source⟩

omit [DecidableEq P] in
theorem selected_open {x : P → A} {p : P} {n : ℕ} (h : S.selected n x p) :
    S.opened p (x p) := by
  induction n with
  | zero => exact False.elim h
  | succ n ih =>
    rw [selected] at h
    exact h.elim ih (fun h => S.success n p _ h.1.1)

variable [Fintype P]

theorem reads_induced (fix : (P → A) → P → A)
    (live : ∀ x p, S.opened p (fix x p) → p ∈ W)
    (inside : ∀ x p, p ∈ W → fix x p = x p)
    (outside : ∀ x y p, p ∉ W → fix x p = fix y p)
    (n : ℕ) (U : Finset P) (E : (P → A) → Prop) (h : S.Reads n U E) :
    Depends ((S.induced W).ball (2 * n) (U ∩ W)) (fun x => E (fix x)) := by
  intro x y he
  apply h
  intro p hp
  have ha (k : ℕ) (hk : k ≤ 2 * n) : S.Agree (· ∈ W) k (fix x) (fix y) p := by
    intro q hq
    have hu := (hq.reverse S.symm).source
    rw [inside x q hu, inside y q hu]
    apply he
    apply (S.induced W).mem_ball.mpr
    refine ⟨p, mem_inter.mpr ⟨hp, hq.source⟩, ?_⟩
    simpa only [Nat.add_sub_of_le hk] using (S.induced_link W hq).grow (2 * n - k)
  have hc : S.Covers (· ∈ W) (fix x) (fix y) :=
    fun q hq => hq.elim (live x q) (live y q)
  refine ⟨?_, fun j hj => S.selected_local j _ _ _ hc p (ha _ (by omega)),
    fun j hj => S.attempt_local (S.selected_local j) j _ _ _ hc p (ha _ (by omega))⟩
  by_cases hw : p ∈ W
  · exact ha 0 (Nat.zero_le _) p (.here hw)
  · exact outside x y p hw

end Schedule

namespace VacancyData

variable {V C : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [DecidableEq C]
  [Fintype C] {R : ℕ} (D : VacancyData P V C R) {B : BitTable P R}

def active := univ.filter (fun p => 0 < D.weight p)

theorem inactive {p : P} (h : p ∉ D.active) : D.weight p = 0 :=
  le_antisymm (le_of_not_gt fun hp => h (mem_filter.mpr ⟨mem_univ _, hp⟩)) (D.weights p).1

def restrictRun (B : BitTable P R) (x : Run P R) (p : P) : PathRecord R :=
  if p ∈ D.active then x p else (fun _ => false, fun i => decide (B.keep p i = 1))

theorem restrict_open (B : BitTable P R) (x : Run P R) (p : P)
    (h : D.schedule.opened p (D.restrictRun B x p)) : p ∈ D.active := by
  by_contra hp
  obtain ⟨i, _, hi⟩ := h
  simp [restrictRun, hp] at hi

theorem restrict_of_mass (hB : D.process.recipe.calibrated B) {x : Run P R}
    (hx : 0 < B.source.law.mass x) : D.restrictRun B x = x := by
  funext p
  by_cases hp : p ∈ D.active
  · simp [restrictRun, hp]
  rw [restrictRun, ite_eq_right hp]
  have hw := D.inactive hp
  have atom : B.source.atom p (x p) ≠ 0 := by
    intro h
    exact hx.ne' (prod_eq_zero (mem_univ p) h)
  change (∏ i, bitMass (B.rate p i) ((x p).1 i)) *
    (∏ i, bitMass (B.keep p i) ((x p).2 i)) ≠ 0 at atom
  apply Prod.ext
  · funext i
    have h : bitMass (B.rate p i) ((x p).1 i) ≠ 0 := by
      intro h
      exact atom (by rw [prod_eq_zero (mem_univ i) h, zero_mul])
    have hr : B.rate p i = 0 := by rw [D.trial_formula hB]; simp [trialRate, hw]
    cases he : (x p).1 i
    · rfl
    · simp [bitMass, he, hr] at h
  · funext i
    have h : bitMass (B.keep p i) ((x p).2 i) ≠ 0 := by
      intro h
      exact atom (by rw [mul_comm, prod_eq_zero (mem_univ i) h, zero_mul])
    have ht : D.process.target p i = 0 := by
      change D.sigma i * D.weight p / D.degree = 0
      simp [hw]
    have hk : B.keep p i = 0 ∨ B.keep p i = 1 := by
      rw [(hB p i).2]
      change thinningRate (D.process.target p i) _ = 0 ∨
        thinningRate (D.process.target p i) _ = 1
      rw [ht, thinningRate]
      split
      · left; simp [clipRate]
      · right; rfl
    change decide (B.keep p i = 1) = _
    rcases hk with hk | hk <;> cases he : (x p).2 i <;> simp [bitMass, hk, he] at h ⊢

theorem restrict_prob (hB : D.process.recipe.calibrated B) (E : Run P R → Prop) :
    B.source.law.prob (fun x => E (D.restrictRun B x)) = B.source.law.prob E := by
  classical
  unfold Law.prob
  apply sum_congr rfl
  intro x hx
  rcases (B.source.law.nonneg x hx).eq_or_lt with he | h
  · simp [← he]
  · simp only [D.restrict_of_mass hB h]

end VacancyData

end

end TotalColoring.Selection

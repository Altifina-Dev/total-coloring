import TotalColoring.OpeningLoss

/-! Simultaneous deletion of paths that collide or exceed a core limit.
We count other selected paths, so the events imply that the focal path
is open and at least the indicated number of other records are open. -/

namespace TotalColoring.Selection
open Finset
open scoped Classical
noncomputable section

namespace Schedule

variable {P A : Type} (S : Schedule P A) (n : ℕ)

theorem opens (x : P → A) (p : P) (h : S.selected n x p) : S.opened p (x p) := by
  induction n with
  | zero => simp [selected] at h
  | succ i ih =>
    rw [selected] at h
    exact h.elim ih fun a => S.success i p (x p) a.1.1

variable [DecidableEq P]

def collisionFree (U : P → Finset P) (x : P → A) (p : P) : Prop :=
  S.selected n x p ∧ ∀ q ∈ U p, q ≠ p → ¬ S.selected n x q

def screened (U Z : P → Finset P) (k : P → ℕ) (x : P → A) (p : P) : Prop :=
  S.collisionFree n U x p ∧ (((Z p).erase p).filter (S.selected n x)).card < k p

theorem screened_count (U Z : P → Finset P) (k : P → ℕ) (x : P → A) (p : P)
    (h : S.screened n U Z k x p) :
    ((Z p).filter (S.screened n U Z k x)).card ≤ k p := by
  let F := (Z p).filter (S.screened n U Z k x)
  have sub : F.erase p ⊆ ((Z p).erase p).filter (S.selected n x) := by
    intro q hq
    obtain ⟨ne, mem⟩ := mem_erase.mp hq
    obtain ⟨inZ, valid⟩ := mem_filter.mp mem
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne, inZ⟩, valid.1.1⟩
  have cmp := (card_le_card sub).trans_lt h.2
  change F.card ≤ k p
  by_cases inside : p ∈ F
  · rw [card_erase_of_mem inside] at cmp
    omega
  · rw [erase_eq_of_notMem inside] at cmp
    exact cmp.le

end Schedule

namespace Source

variable {P A : Type} [Fintype P] [DecidableEq P] [Fintype A]
    (D : Source P A) (S : Schedule P A) (n : ℕ)

omit [Fintype P] [DecidableEq P] in
theorem open_nonneg (p : P) : 0 ≤ D.openRate S p := by
  unfold openRate
  exact sum_nonneg fun a _ => by split <;> first | exact D.nonneg p a | exact le_rfl

theorem screening_loss (U Z : P → Finset P) (k : P → ℕ) (p : P) (pos : 0 < k p) :
    D.law.prob (fun x => S.selected n x p) -
      D.law.prob (fun x => S.screened n U Z k x p) ≤
      D.openRate S p * ((∑ q ∈ U p, D.openRate S q) +
        (∑ q ∈ Z p, D.openRate S q) / k p) := by
  let E := fun x => S.selected n x p
  let F := fun x => S.collisionFree n U x p
  let H := fun x => S.screened n U Z k x p
  have one := D.law.prob_close E F (fun x => E x ∧ ¬F x) (by
    intro x h
    exact ⟨fun e => Classical.byContradiction fun a => h ⟨e, a⟩, fun f => f.1⟩)
  have two := D.law.prob_close F H (fun x => F x ∧ ¬H x) (by
    intro x h
    exact ⟨fun f => Classical.byContradiction fun a => h ⟨f, a⟩, fun b => b.1⟩)
  have l₁ := D.collision S p (U p) (fun x => E x ∧ ¬F x) (by
    intro x h
    refine ⟨S.opens n x p h.1, ?_⟩
    by_contra! no
    exact h.2 ⟨h.1, fun q hq ne chosen => no q hq ne (S.opens n x q chosen)⟩)
  have l₂ := D.crowded S p ((Z p).erase p) (notMem_erase _ _) pos
    (fun x => F x ∧ ¬H x) (by
      intro x h
      refine ⟨S.opens n x p h.1.1, le_trans (le_of_not_gt fun a => h.2 ⟨h.1, a⟩)
        (card_le_card ?_)⟩
      intro q hq
      obtain ⟨mem, chosen⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem, S.opens n x q chosen⟩)
  have enlarge := sum_le_sum_of_subset_of_nonneg (erase_subset p (Z p))
    (fun q _ _ => D.open_nonneg S q)
  have cmp := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left enlarge (D.open_nonneg S p)) (Nat.cast_nonneg (α := ℝ) (k p))
  rw [mul_add, ← mul_div_assoc]
  change D.law.prob E - D.law.prob H ≤ _
  linarith only [(le_abs_self _).trans (one.trans l₁),
    (le_abs_self _).trans (two.trans (l₂.trans cmp))]

end Source
end
end TotalColoring.Selection

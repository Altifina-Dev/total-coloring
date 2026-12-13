import TotalColoring.ContactForcedRates
import TotalColoring.ScoreMoments

/-! Section 8. Center a statistic of the selections through round n
at its mean under a forced trial. The resampling argument uses the
forced product law throughout. Only the two rate bounds are compared
with the original calibrated law. -/

namespace TotalColoring.Selection

open Finset
open scoped Classical
noncomputable section

namespace Schedule

variable {P A : Type} [Fintype P]

/-- Changing the selections changes the statistic by at most the sum
of the weights at the paths whose selection status changed. -/
def Sensitive (L : Schedule P A) (n : ℕ) (f : (P → A) → ℝ) (w : P → ℝ) : Prop :=
  ∀ x y, |f x - f y| ≤ ∑ q, if ¬(L.selected n x q ↔ L.selected n y q) then w q else 0

theorem Sensitive.change [DecidableEq P] {L : Schedule P A} {n : ℕ}
    {f : (P → A) → ℝ} {w : P → ℝ} (h : L.Sensitive n f w) (nn : ∀ q, 0 ≤ w q)
    (p : P) (z : Copies P A) :
    |Source.change f p z| ≤ ∑ q, if L.either z q ∧
        ∃ t ∈ ({q} : Finset P), Link L.adj (L.either z) (2 * n) t p then w q else 0 := by
  have cover : L.Covers (L.either z) z.1 (Source.flipOn {p} z).1 := by
    intro q hq
    rcases hq with old | new
    · exact .inl old
    by_cases eq : q = p
    · exact .inr (by simpa [Source.flipOn, eq] using new)
    · exact .inl (by simpa [Source.flipOn, eq] using new)
  refine (h z.1 (Source.flipOn {p} z).1).trans (sum_le_sum ?_)
  intro q _
  split
  next changed =>
    have link : Link L.adj (L.either z) (2 * n) q p := by
      by_contra miss
      apply changed
      apply L.selected_local n _ _ _ cover q
      intro r hr
      have ne : r ≠ p := fun eq => miss (eq ▸ hr)
      simp [Source.flipOn, ne]
    rw [ite_eq_left ⟨link.source, q, mem_singleton_self q, link⟩]
  next =>
    split
    · exact nn q
    · exact le_rfl

end Schedule

namespace VacancyData

variable {P Z C : Type} [Fintype P] [DecidableEq P] [DecidableEq Z] [DecidableEq C]
    [Fintype C] {R : ℕ} (W : VacancyData P Z C R) {B : BitTable P R}

def historyPrice (n : ℕ) (a b : ℝ) (k : ℕ) :=
  let m := k * (4 * n + 3)
  Source.budget (fun _ => 1) k *
    (a * ((b + 2 + m) * (12 * W.budgetConstant + 2 + m) ^ (4 * n + 2))) ^ k

theorem history_moment (hB : W.process.recipe.calibrated B) (p : P) (i : Fin R)
    (n : ℕ) (f : Run P R → ℝ) (w : P → ℝ) {a b : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ a)
    (roots : ∑ q, w q * B.source.pairRate W.schedule q ≤ b)
    (sensitive : W.schedule.Sensitive n f w) (k : ℕ) :
    (B.force p i).source.law.avg (fun x =>
      |f x - (B.force p i).source.law.avg f| ^ (2 * k)) ≤ W.historyPrice n a b k := by
  let D := (B.force p i).source
  let mask : RouteCount.Row P := fun q => {q}
  let row : RouteCount.Row P := fun q => insert q (W.schedule.adj q)
  let L := mask :: (List.replicate (2 * n) row ++ List.replicate (2 * n) row ++ [mask])
  have len : L.length = 4 * n + 2 := by
    simp only [L, List.length_cons, List.length_append, List.length_replicate, List.length_nil]
    omega
  have single (q : P) : ∑ r ∈ mask q, D.pairRate W.schedule r ≤ 12 * W.budgetConstant + 2 := by
    have sub : mask q ⊆ row q := singleton_subset_iff.mpr (mem_insert_self _ _)
    exact (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ =>
      (D.pair_bounds W.schedule r).1)).trans (W.force_closed_budget hB p i q)
  have cost : ∀ N ∈ L, ∀ q, ∑ r ∈ N q, D.pairRate W.schedule r ≤ 12 * W.budgetConstant + 2 := by
    intro N mem q
    simp only [L, List.mem_cons, List.mem_append, List.mem_replicate,
      List.not_mem_nil, or_false] at mem
    rcases mem with h | ((⟨_, h⟩ | ⟨_, h⟩) | h)
    · exact h.symm ▸ single q
    · subst N
      exact W.force_closed_budget hB p i q
    · subst N
      exact W.force_closed_budget hB p i q
    · exact h.symm ▸ single q
  have nn (q : P) : 0 ≤ w q := (hw q).1
  have cap (q : P) : w q ≤ 1 := (hw q).2.trans ha.2
  have root : ∑ q, w q * D.pairRate W.schedule q ≤ b + 2 :=
    (W.force_root_budget hB p i w nn cap).trans (add_le_add_left roots _)
  have hb : 0 ≤ b + 2 := (sum_nonneg fun q _ =>
    mul_nonneg (nn q) (D.pair_bounds W.schedule q).1).trans root
  have est (z : Copies P (PathRecord R)) :
      ∑ q, Source.change f q z ^ 2 ≤ a * RouteCount.starts (W.schedule.either z) L w :=
    RouteCount.influence_sq W.schedule.adj mask mask (W.schedule.either z) (2 * n)
      w (fun q => Source.change f q z) W.schedule.symm
      (fun q r => by simp only [mask, mem_singleton, eq_comm]) nn (fun q => (hw q).2)
      (fun q => sensitive.change nn q z)
  have pos := W.budget_nn
  have bound := RouteCount.resampling_bound D W.schedule f w nn cap L
    (by positivity : 0 ≤ 12 * W.budgetConstant + 2) hb ha.1 cost root est k
  simpa only [len, historyPrice, Nat.add_assoc, show (2 + 1 : ℕ) = 3 by decide] using bound

end VacancyData
end
end TotalColoring.Selection

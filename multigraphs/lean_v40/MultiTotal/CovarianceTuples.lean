import TotalColoring.SelectionCovarianceReach
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Open conflict walks as tuples

A walk of length j has j+1 positions. An object appearing more than once
is required to be open only once, so the probability estimate is a product
over the image of the tuple.
-/

namespace MultiTotal.Covariance

open Finset TotalColoring.Selection
open scoped Classical
noncomputable section

variable {Q A : Type} {adj : Q → Finset Q} {live : Q → Prop} {x y : Q} {n : ℕ}

def Consecutive (adj : Q → Finset Q) {j : ℕ} (t : Fin (j + 1) → Q) : Prop :=
  ∀ i : Fin j, t i.succ ∈ adj (t i.castSucc)

theorem tuple (h : Link adj live n x y) :
    ∃ j ≤ n, ∃ t : Fin (j + 1) → Q, t 0 = x ∧ t (Fin.last j) = y ∧
      Consecutive adj t ∧ ∀ i, live (t i) := by
  induction h with
  | @here k p hp =>
    refine ⟨0, Nat.zero_le _, fun _ => p, rfl, rfl, ?_, fun _ => hp⟩
    exact fun i => Fin.elim0 i
  | @step k p q r hp edge _ ih =>
    obtain ⟨j, hj, t, first, last, follows, opened⟩ := ih
    let u : Fin (j + 1 + 1) → Q := Fin.cons p t
    refine ⟨j + 1, Nat.succ_le_succ hj, u, ?_, ?_, ?_, ?_⟩
    · exact Fin.cons_zero ..
    · change u (Fin.last j).succ = r
      simpa only [u, Fin.cons_succ] using last
    · intro i
      cases i using Fin.cases with
      | zero =>
        change u (0 : Fin (j + 1)).succ ∈ adj (u 0)
        simpa only [u, Fin.cons_succ, Fin.cons_zero, first] using edge
      | succ i =>
        change u i.succ.succ ∈ adj (u i.castSucc.succ)
        simpa only [u, Fin.cons_succ] using follows i
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [u, Fin.cons_zero] using hp
      | succ i => simpa only [u, Fin.cons_succ] using opened i

variable [Fintype Q] [DecidableEq Q] [Fintype A]

def walks (adj : Q → Finset Q) (U V : Finset Q) (j : ℕ) : Finset (Fin (j + 1) → Q) :=
  univ.filter fun t => t 0 ∈ U ∧ t (Fin.last j) ∈ V ∧ Consecutive adj t

def pathSum (adj : Q → Finset Q) (U V : Finset Q) (n : ℕ) (p : Q → ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), ∑ t ∈ walks adj U V j, ∏ q ∈ univ.image t, 2 * p q

theorem joined_le (D : Source Q A) (S : Schedule Q A) (U V : Finset Q)
    (n : ℕ) (p : Q → ℝ) (hp : ∀ q, D.openRate S q ≤ p q) :
    D.copies.prob (S.joined n U V) ≤ pathSum S.adj U V n p := by
  let F (j : ℕ) (z : Copies Q A) :=
    ∃ t ∈ walks S.adj U V j, ∀ q ∈ univ.image t, S.either z q
  have cover (z : Copies Q A) (h : S.joined n U V z) : ∃ j ∈ range (n + 1), F j z := by
    obtain ⟨a, ha, b, hb, link⟩ := h
    obtain ⟨j, hj, t, ht, ht', ok, live⟩ := tuple link
    refine ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), t, mem_filter.mpr
      ⟨mem_univ _, ht.symm ▸ ha, ht'.symm ▸ hb, ok⟩, ?_⟩
    intro q hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    exact live i
  refine (D.copies.finite_cover _ _ F cover).trans (sum_le_sum fun j _ => ?_)
  let G (t : Fin (j + 1) → Q) (z : Copies Q A) := ∀ q ∈ univ.image t, S.either z q
  refine (D.copies.finite_cover (F j) (walks S.adj U V j) G (fun _ h => h)).trans
    (sum_le_sum fun t _ => ?_)
  exact D.all_open_le S (univ.image t) (fun q => 2 * p q)
    (fun q => mul_le_mul_of_nonneg_left (hp q) (by norm_num))

end
end MultiTotal.Covariance

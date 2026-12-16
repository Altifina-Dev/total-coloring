import MultiTotalNext.RoundStageSchedule
import MultiTotalNext.RoundStageRestore

/-!
# A uniform schedule for Section 7

Every stage starts with the same width and one common degree threshold.
Starting from the degree bounds of the working factor and the gap β/3,
the step theorem keeps enough gap for the next application of rounding
provided the restoration meets its incidence bound.
-/

namespace MultiTotal.Stage

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

def margin (d N : ℕ) (β γ : ℝ) (l : ℕ) := β / 3 - l * drop d N γ

structure Plan (d j N p : ℕ) (β γ : ℝ) : Prop where
  w : Width d j
  np : 0 < N
  bp : 0 < β
  le : β ≤ 1
  gp : 0 < γ
  big : 37 ^ 8 ≤ d
  slack : 6 ≤ γ * ticks d
  room : 3 + 8 / γ ≤ γ * d / 4
  budget : totalDrop d N γ ≤ β / 6
  select : Selects d j N p β γ

theorem plan (p N : ℕ) (np : 0 < N) (β γ : ℝ) (bp : 0 < β) (le : β ≤ 1) (gp : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ j, Plan d j N p β γ := by
  obtain ⟨A, wa⟩ := width
  obtain ⟨B, sb⟩ := stage p N np β γ bp le gp
  obtain ⟨C, ac⟩ := asymptotic N β γ bp gp
  refine ⟨max A (max B C), ?_⟩
  intro d hd
  obtain ⟨da, rest⟩ := max_le_iff.mp hd
  obtain ⟨db, dc⟩ := max_le_iff.mp rest
  obtain ⟨j, w⟩ := wa d da
  obtain ⟨big, slack, room, budget⟩ := ac d dc
  exact ⟨j, w, np, bp, le, gp, big, slack, room, budget, sb d db j w⟩

variable {d j N p l r s h t : ℕ} {β γ : ℝ} (P : Plan d j N p β γ)

include P

theorem Plan.starting_degree
    (first : (1 - γ / 4) * d - 1 - 8 / γ ≤ h) (hd : h ≤ d) (even : Even h)
    (late : γ * d ≤ s) (split : r + s = d + 2) (taken : l * 2 ^ j ≤ r) :
    l * 2 ^ j ≤ h ∧ γ * d / 2 ≤ ((h - l * 2 ^ j : ℕ) : ℝ) ∧ h - l * 2 ^ j ≤ d ∧
      Even (h - l * 2 ^ j) ∧ l + 1 ≤ 2 * ticks d + 1 := by
  have gp := P.gp
  have sum : (r : ℝ) + s = d + 2 := by exact_mod_cast split
  have prev := Nat.cast_le (α := ℝ) |>.mpr taken
  have low : γ * d / 2 ≤ (h : ℝ) - ((l * 2 ^ j : ℕ) : ℝ) := by
    linarith only [P.room, sum, prev, first, late]
  have ok : l * 2 ^ j ≤ h := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact sub_nonneg.mp ((by positivity : 0 ≤ γ * d / 2).trans low)
  refine ⟨ok, by rw [Nat.cast_sub ok]; exact low, (Nat.sub_le _ _).trans hd, ?_,
    P.w.stages l (ok.trans hd)⟩
  obtain ⟨a, ha⟩ := even
  obtain ⟨b, hb⟩ := P.w.even.mul_left l
  exact ⟨a - b, by omega⟩

theorem Plan.margins (limit : l * 2 ^ j ≤ d) :
    β / 6 ≤ margin d N β γ l ∧ 0 ≤ margin d N β γ l ∧ margin d N β γ l ≤ 1 := by
  have gp := P.gp
  have pos : 0 ≤ drop d N γ := by unfold drop root; positivity
  have count : (l : ℝ) + 1 ≤ 2 * (ticks d : ℝ) + 1 := by exact_mod_cast P.w.stages l limit
  have bound := (mul_le_mul_of_nonneg_right
    (show (l : ℝ) ≤ 2 * ticks d + 1 by linarith only [count]) pos).trans
    ((P.w.cumulative gp P.np).trans P.budget)
  unfold margin
  have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) pos
  exact ⟨by linarith only [bound], by linarith only [bound, P.bp], by linarith only [nn, P.le]⟩

variable {V E I F : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {A : Finset E} {T : Finset (Finset V)}

theorem Plan.choose (limit : l * 2 ^ j ≤ d) (high : γ * d / 2 ≤ t) (td : t ≤ d)
    (even : Even t) (cap : r ≤ 2 ^ j) (mu : G.mu ≤ 2) (reg : ∀ x, (G.star A x).card = t)
    (gap : Gap G A t (N*d) (margin d N β γ l))
    (few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p)
    (small : ∀ S ∈ T, S.card ≤ 1001 * (N*d)) :
    ∃ M : Fin r → Finset E, Picked G A T d N j t r γ M := by
  apply P.select t r high td even cap G A T mu reg _ few small
  intro S hs
  refine (gap S hs).trans ?_
  have h := (P.margins limit).1
  gcongr

omit [DecidableEq V] in
theorem Plan.step [Fintype I] [Fintype F] [DecidableEq I] [DecidableEq F]
    {M : Fin (2 ^ j) → Finset E} (pick : Picked G A T d N j t (2^j) γ M)
    (limit : l * 2 ^ j ≤ d) (large : γ * d / 2 ≤ t) (reg : ∀ x, (G.star A x).card = t)
    (gap : Gap G A t (N*d) (margin d N β γ l))
    (keep : Finset (I × ↥(A \ univ.biUnion M))) (X : Graph (I × V) F)
    (cap : ∀ x, (X.deg x : ℝ) ≤ 23 * err d) :
    Gap (after G (A \ univ.biUnion M) keep X) univ (t - 2 ^ j) (N*d) (margin d N β γ (l+1)) := by
  obtain ⟨_, nn, le⟩ := P.margins limit
  have eq : margin d N β γ (l + 1) = margin d N β γ l - drop d N γ := by
    unfold margin
    push_cast
    ring
  rw [eq]
  exact pick.restored P.w P.gp P.np P.big P.slack large nn le reg gap keep X cap

end
end MultiTotal.Stage

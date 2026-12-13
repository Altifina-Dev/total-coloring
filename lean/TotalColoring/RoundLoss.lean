import TotalColoring.RoundMerge
import TotalColoring.KempeEnds
import TotalColoring.DivideTailMoment
import TotalColoring.Resample

/-! Merging two matchings by connected components preserves the
matching property. A fair bit averages the two loss counts. Only
ends of a component can change their status when its bit is flipped. -/

namespace TotalColoring.Round

open Finset SimpleGraph Selection
open scoped Classical
noncomputable section

variable {X : Type} (A B : SimpleGraph X)

theorem merge_thin (a : Thin A) (b : Thin B) (f : (chain A B).ConnectedComponent → Bool) :
    Thin (merge A B f) := by
  intro x y z hy hz
  by_cases h : f (mark A B x) = true
  · exact a x y z (by simpa [merge, h] using hy) (by simpa [merge, h] using hz)
  · exact b x y z (by simpa [merge, h] using hy) (by simpa [merge, h] using hz)

theorem free_merge (f : (chain A B).ConnectedComponent → Bool) (x : X) :
    free (merge A B f) x ↔ if f (mark A B x) then free A x else free B x := by
  by_cases h : f (mark A B x) = true <;> simp [free, merge, h]

private def lossAt (x : X) : ℝ := if free A x then 1 else 0

private theorem losses_sum (T : Finset X) : losses A T = ∑ x ∈ T, lossAt A x :=
  (sum_boole (free A) T).symm

theorem mean_losses [Fintype (chain A B).ConnectedComponent]
    [DecidableEq (chain A B).ConnectedComponent] (T : Finset X) :
    (Divide.fair (chain A B).ConnectedComponent).law.avg (fun f => losses (merge A B f) T) =
      (losses A T + losses B T) / 2 := by
  simp only [losses_sum, Law.avg_sum, ← sum_add_distrib]
  rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  let F (b : Bool) := if b then lossAt A x else lossAt B x
  have eq (f : (chain A B).ConnectedComponent → Bool) :
      lossAt (merge A B f) x = F (f (mark A B x)) := by
    cases h : f (mark A B x) <;> simp [lossAt, free_merge, h, F]
  simp_rw [eq]
  calc
    _ = ∑ b : Bool, bitMass (1 / 2) b * F b :=
      bernoulli_avg_coordinate (fun _ => 1 / 2) (fun _ => by norm_num) (mark A B x) F
    _ = _ := by simp [bitMass, F]; ring

variable [Fintype X]

private theorem thin_degree (G : SimpleGraph X) [DecidableRel G.Adj] (h : Thin G) (x : X) :
    G.degree x ≤ 1 := by
  rw [← card_neighborFinset_eq_degree]
  exact card_le_one.mpr fun y hy z hz =>
    h x y z ((G.mem_neighborFinset _ _).mp hy) ((G.mem_neighborFinset _ _).mp hz)

theorem chain_low [DecidableRel (chain A B).Adj] (a : Thin A) (b : Thin B) (x : X) :
    (chain A B).degree x ≤ 2 := by
  have eq : (chain A B).neighborFinset x = A.neighborFinset x ∪ B.neighborFinset x := by
    ext y
    rw [mem_neighborFinset, mem_union, mem_neighborFinset, mem_neighborFinset]
    rfl
  rw [← card_neighborFinset_eq_degree, eq]
  refine (card_union_le _ _).trans ?_
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
  exact Nat.add_le_add (thin_degree A a x) (thin_degree B b x)

private theorem free_end [DecidableRel (chain A B).Adj] (a : Thin A) (b : Thin B) (x : X)
    (miss : free A x ∨ free B x) : (chain A B).degree x ≤ 1 := by
  have side (y : X) (hy : y ∈ (chain A B).neighborFinset x) : A.Adj x y ∨ B.Adj x y :=
    ((chain A B).mem_neighborFinset _ _).mp hy
  rw [← card_neighborFinset_eq_degree]
  apply card_le_one.mpr
  intro y hy z hz
  rcases miss with h | h
  · exact b x y z ((side y hy).resolve_left (h y)) ((side z hz).resolve_left (h z))
  · exact a x y z ((side y hy).resolve_right (h y)) ((side z hz).resolve_right (h z))

private theorem loss_gap (a : Thin A) (b : Thin B) (T : Finset X)
    (i : (chain A B).ConnectedComponent) (f g : (chain A B).ConnectedComponent → Bool)
    (agree : ∀ j, j ≠ i → f j = g j) :
    losses (merge A B f) T ≤ losses (merge A B g) T + 2 := by
  let ends := univ.filter fun x => mark A B x = i ∧ (chain A B).degree x ≤ 1
  have small : ends.card ≤ 2 := Kempe.ends_le _ (chain_low A B a b) i
  have sub : T.filter (free (merge A B f)) ⊆ T.filter (free (merge A B g)) ∪ ends := by
    intro x hx
    obtain ⟨ht, hf⟩ := mem_filter.mp hx
    rw [free_merge] at hf
    by_cases h : mark A B x = i
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h, free_end A B a b x ?_⟩)
      split at hf
      · exact .inl hf
      · exact .inr hf
    · refine mem_union_left _ (mem_filter.mpr ⟨ht, ?_⟩)
      rw [free_merge, ← agree _ h]
      exact hf
  unfold losses
  exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left small _))

theorem loss_change (a : Thin A) (b : Thin B) (T : Finset X)
    (i : (chain A B).ConnectedComponent) (f g : (chain A B).ConnectedComponent → Bool)
    (agree : ∀ j, j ≠ i → f j = g j) :
    |losses (merge A B f) T - losses (merge A B g) T| ≤ 2 := by
  have up := loss_gap A B a b T i f g agree
  have down := loss_gap A B a b T i g f (fun j h => (agree j h).symm)
  exact abs_le.mpr ⟨by linarith only [down], by linarith only [up]⟩

end
end TotalColoring.Round

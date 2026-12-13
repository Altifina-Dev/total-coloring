import TotalColoring.SelectionCovarianceReach

/-!
# A finite local lemma with real masses

The probability of avoiding a set of events loses a factor of at most
one minus the assigned weight each time another event is excluded.
The proof uses joint probabilities throughout, so zero-mass outcomes
and empty conditions require no conditional probability convention.
-/

namespace TotalColoring.Selection

open Finset

noncomputable section

variable {Ω I : Type*}

def avoids (E : I → Ω → Prop) (S : Finset I) (x : Ω) : Prop := ∀ j ∈ S, ¬ E j x

namespace Law

variable (μ : Law Ω) (E : I → Ω → Prop) [DecidableEq I]

theorem avoid_insert (S : Finset I) (i : I) :
    μ.prob (avoids E (insert i S)) + μ.prob (fun x => E i x ∧ avoids E S x) =
      μ.prob (avoids E S) := by
  classical
  unfold prob
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have he : avoids E (insert i S) x ↔ ¬E i x ∧ avoids E S x := by simp [avoids]
  by_cases h : E i x <;> simp [he, h]

private theorem avoid_step (S : Finset I) (i : I) (w : ℝ)
    (bound : μ.prob (fun x => E i x ∧ avoids E S x) ≤ w * μ.prob (avoids E S)) :
    μ.prob (avoids E S) * (1 - w) ≤ μ.prob (avoids E (insert i S)) := by
  linarith only [bound, μ.avoid_insert E S i]

/-- Add a family of exclusions to the base condition. The single-step
bounds are used only on proper subsets of the enlarged family. -/
theorem avoid_extend (weight : I → ℝ) (N K : Finset I) (hd : Disjoint K N)
    (hw : ∀ i ∈ K, weight i < 1)
    (bound : ∀ S ⊂ K ∪ N, ∀ i ∈ K, i ∉ S →
      μ.prob (fun x => E i x ∧ avoids E S x) ≤ weight i * μ.prob (avoids E S)) :
    μ.prob (avoids E N) * ∏ i ∈ K, (1 - weight i) ≤ μ.prob (avoids E (K ∪ N)) := by
  suffices ∀ L ⊆ K, μ.prob (avoids E N) * ∏ i ∈ L, (1 - weight i) ≤
      μ.prob (avoids E (L ∪ N)) from this K (Subset.refl _)
  intro L sub
  induction L using Finset.induction_on with
  | empty => simp
  | @insert i L hi ih =>
    obtain ⟨hik, hl⟩ := insert_subset_iff.mp sub
    have out : i ∉ L ∪ N := fun h =>
      (mem_union.mp h).elim hi (disjoint_left.mp hd hik)
    have strict : L ∪ N ⊂ K ∪ N :=
      ⟨union_subset_union hl (Subset.refl _), fun rev => out (rev (mem_union_left _ hik))⟩
    rw [prod_insert hi, mul_comm (1 - weight i), ← mul_assoc, insert_union]
    exact (mul_le_mul_of_nonneg_right (ih hl) (sub_nonneg.mpr (hw i hik).le)).trans
      (μ.avoid_step E _ _ _ (bound _ strict i hik out))

variable (all : Finset I) (dep : I → Finset I) (w : I → ℝ)
  (range_w : ∀ i ∈ all, 0 ≤ w i ∧ w i < 1)
  (budget : ∀ i ∈ all, ∀ K ⊆ dep i, K ⊆ all →
    μ.prob (E i) ≤ w i * ∏ j ∈ K, (1 - w j))
  (outside : ∀ i ∈ all, ∀ S ⊆ all, i ∉ S → Disjoint S (dep i) →
    μ.prob (fun x => E i x ∧ avoids E S x) ≤ μ.prob (E i) * μ.prob (avoids E S))

include range_w budget outside in
theorem avoid_bound (S : Finset I) (sub : S ⊆ all) (i : I) (hi : i ∈ all) (out : i ∉ S) :
    μ.prob (fun x => E i x ∧ avoids E S x) ≤ w i * μ.prob (avoids E S) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    let N := S \ dep i
    let K := S ∩ dep i
    have hn : N ⊆ S := sdiff_subset
    have hk : K ⊆ S := inter_subset_left
    have hd : Disjoint N (dep i) := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
    have decomp : K ∪ N = S := by
      ext j
      simp only [K, N, mem_union, mem_sdiff, mem_inter]
      tauto
    have ht : μ.prob (avoids E N) * ∏ j ∈ K, (1 - w j) ≤ μ.prob (avoids E S) := by
      refine le_trans (μ.avoid_extend E w N K (hd.symm.mono_left inter_subset_right)
        (fun j hj => (range_w j (sub (hk hj))).2) ?_) (by rw [decomp])
      intro U hu j hj hj'
      rw [decomp] at hu
      exact ih U hu (hu.1.trans sub) j (sub (hk hj)) hj'
    calc
      _ ≤ μ.prob (fun x => E i x ∧ avoids E N x) :=
        μ.prob_mono (fun _ h => ⟨h.1, fun j hj => h.2 j (hn hj)⟩)
      _ ≤ μ.prob (E i) * μ.prob (avoids E N) :=
        outside i hi N (hn.trans sub) (fun h => out (hn h)) hd
      _ ≤ (w i * ∏ j ∈ K, (1 - w j)) * μ.prob (avoids E N) :=
        mul_le_mul_of_nonneg_right (budget i hi K inter_subset_right (hk.trans sub))
          (μ.prob_nonneg _)
      _ = w i * (μ.prob (avoids E N) * ∏ j ∈ K, (1 - w j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (range_w i hi).1

include range_w budget outside in
theorem local_lemma :
    ∃ x ∈ μ.outcomes, 0 < μ.mass x ∧ avoids E all x := by
  have main := μ.avoid_extend E w ∅ all (by simp) (fun i hi => (range_w i hi).2) (by
    intro S hS i hi out
    rw [union_empty] at hS
    exact μ.avoid_bound E all dep w range_w budget outside S hS.1 i hi out)
  have he : avoids E ∅ = (fun _ => True) := by funext x; simp [avoids]
  rw [he, prob_true, one_mul, union_empty] at main
  have pos := (prod_pos (s := all) (f := fun i => 1 - w i)
    (fun i hi => sub_pos.mpr (range_w i hi).2)).trans_le main
  by_contra hn
  apply not_le_of_gt pos
  apply sum_nonpos
  intro x hx
  split
  · rename_i h
    exact le_of_not_gt fun hpos => hn ⟨x, hx, hpos, h⟩
  · exact le_rfl

end Law

end

end TotalColoring.Selection

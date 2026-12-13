import TotalColoring.SlotsTightGroups

/-!
# Avoiding dependent events by finite counting

Use cardinalities throughout. If a family of events has been excluded,
first remove the neighbors of the event under consideration. A union
bound and induction show that excluding those neighbors loses at most
half the remaining assignments.
-/

namespace TotalColoring.Tight

open Finset
open scoped Classical
noncomputable section

variable {E W : Type*} [DecidableEq E]

def avoids (bad : E → W → Prop) (Ω : Finset W) (S : Finset E) :=
  Ω.filter fun w => ∀ e ∈ S, ¬bad e w

def hits (bad : E → W → Prop) (Ω : Finset W) (S : Finset E) (e : E) :=
  (avoids bad Ω S).filter (bad e)

variable (bad : E → W → Prop) (Ω : Finset W)
    (near : E → E → Prop) (weight : E → ℝ) (all : Finset E)

theorem avoids_insert (S : Finset E) (e : E) :
    (avoids bad Ω (insert e S)).card + (hits bad Ω S e).card = (avoids bad Ω S).card := by
  have eq : avoids bad Ω (insert e S) = (avoids bad Ω S).filter fun w => ¬bad e w := by
    ext w
    simp [avoids, and_left_comm, and_comm]
  rw [eq, add_comm]
  exact card_filter_add_card_filter_not _

theorem neighbor_loss (S T : Finset E) :
    (avoids bad Ω T).card ≤ (avoids bad Ω S).card + ∑ e ∈ S \ T, (hits bad Ω T e).card := by
  let U := (S \ T).biUnion (hits bad Ω T)
  have incl : avoids bad Ω T ⊆ avoids bad Ω S ∪ U := by
    intro w hw
    by_cases h : ∀ e ∈ S, ¬bad e w
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hw).1, h⟩)
    push Not at h
    obtain ⟨e, he, yes⟩ := h
    have out : e ∉ T := fun ht => (mem_filter.mp hw).2 e ht yes
    exact mem_union_right _ (mem_biUnion.mpr ⟨e, mem_sdiff.mpr ⟨he, out⟩,
      mem_filter.mpr ⟨hw, yes⟩⟩)
  exact ((card_le_card incl).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (card_biUnion_le) _)

/-- The nonneighbor hypothesis is a count with no division by a
conditional probability. It continues to hold for empty conditions. -/
theorem avoid_events (existsStart : Ω.Nonempty)
    (range : ∀ e ∈ all, 0 ≤ weight e ∧ weight e < 1)
    (sum : ∀ e ∈ all, ∀ T ⊆ all, (∀ f ∈ T, near e f) → ∑ f ∈ T, weight f ≤ 1 / 2)
    (conditional : ∀ e ∈ all, ∀ S ⊆ all, (∀ f ∈ S, ¬near e f) →
      2 * ((hits bad Ω S e).card : ℝ) ≤ weight e * (avoids bad Ω S).card) :
    ∃ w ∈ Ω, ∀ e ∈ all, ¬bad e w := by
  have bound (S : Finset E) (sub : S ⊆ all) (e : E) (he : e ∈ all) :
      ((hits bad Ω S e).card : ℝ) ≤ weight e * (avoids bad Ω S).card := by
    induction S using Finset.strongInductionOn generalizing e with
    | _ S ih =>
      let N := S.filter fun f => ¬near e f
      have inside : N ⊆ S := filter_subset _ _
      have lo := conditional e he N (inside.trans sub) (fun _ h => (mem_filter.mp h).2)
      have dec : hits bad Ω S e ⊆ hits bad Ω N e :=
        fun _ h => mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,
          fun f hf => (mem_filter.mp (mem_filter.mp h).1).2 f (inside hf)⟩, (mem_filter.mp h).2⟩
      have half : ((avoids bad Ω N).card : ℝ) ≤ 2 * (avoids bad Ω S).card := by
        by_cases eq : N = S
        · rw [eq]
          linarith only [Nat.cast_nonneg (α := ℝ) (avoids bad Ω S).card]
        have strict : N ⊂ S := ⟨inside, fun rev => eq (Subset.antisymm inside rev)⟩
        have nearOnly (f) (hf : f ∈ S \ N) : near e f := by
          obtain ⟨mem, out⟩ := mem_sdiff.mp hf
          exact Classical.byContradiction fun h => out (mem_filter.mpr ⟨mem, h⟩)
        have cap := sum e he (S \ N) (sdiff_subset.trans sub) nearOnly
        have loss : (∑ f ∈ S \ N, ((hits bad Ω N f).card : ℝ)) ≤
            1 / 2 * (avoids bad Ω N).card := by
          apply le_trans _ (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _))
          rw [sum_mul]
          exact sum_le_sum fun f hf => ih N strict (inside.trans sub) f
            (sub (mem_sdiff.mp hf).1)
        have raw := Nat.cast_le (α := ℝ) |>.mpr (neighbor_loss bad Ω S N)
        rw [Nat.cast_add, Nat.cast_sum] at raw
        linarith only [raw, loss]
      linarith only [lo, mul_le_mul_of_nonneg_left half (range e he).1,
        (Nat.cast_le.mpr (card_le_card dec) : ((hits bad Ω S e).card : ℝ) ≤ _)]
  have nonempty (S : Finset E) (sub : S ⊆ all) : 0 < (avoids bad Ω S).card := by
    induction S using Finset.induction_on with
    | empty => simpa [avoids] using card_pos.mpr existsStart
    | @insert e S _ ih =>
      obtain ⟨he, sub⟩ := insert_subset_iff.mp sub
      have pos : (0 : ℝ) < (avoids bad Ω S).card := by exact_mod_cast ih sub
      have small := (bound S sub e he).trans_lt (mul_lt_of_lt_one_left pos (range e he).2)
      have lt : (hits bad Ω S e).card < (avoids bad Ω S).card := by exact_mod_cast small
      have := avoids_insert bad Ω S e
      omega
  obtain ⟨w, hw⟩ := card_pos.mp (nonempty all (Subset.refl _))
  exact ⟨w, mem_filter.mp hw⟩

end
end TotalColoring.Tight

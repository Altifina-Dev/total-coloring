import MultiBalance.OrdinaryClass

/-! Incidence formulas for a recolored spanning subgraph. -/

namespace MultiTotal.Stage

open Finset Graph
open scoped Classical
noncomputable section

variable {V E K W : Type} {G : Graph V E} {Z : Finset E}
    (A : (G.spanning Z).Painting K) (j : K)

theorem paintClass_map (S : Finset W) (f : W ↪ V) :
    A.coverage (S.map f) j = ∑ x : ↥S, (G.star (paintClass A j) (f x.val)).card := by
  rw [← paintClass_hits, hits, sum_map]
  exact (sum_attach S (fun x => (G.star (paintClass A j) (f x)).card)).symm

variable [DecidableEq E] (B : Finset E)

theorem paintClass_sub_le (S : Finset W) (f : W ↪ V) :
    (∑ x : ↥S, (G.star (paintClass A j ∩ B) (f x.val)).card) ≤
      A.coverage (S.map f) j := by
  rw [paintClass_map]
  apply sum_le_sum
  intro x _
  exact card_le_card (filter_subset_filter _ inter_subset_left)

theorem paintClass_sub_eq (S : Finset W) (f : W ↪ V)
    (old : ∀ x ∈ S, ∀ e ∈ Z, G.Inc (f x) e → e ∈ B) :
    (∑ x : ↥S, (G.star (paintClass A j ∩ B) (f x.val)).card) =
      A.coverage (S.map f) j := by
  rw [paintClass_map]
  refine sum_congr rfl fun x _ => congrArg Finset.card ?_
  ext e
  rw [G.mem_star, G.mem_star, mem_inter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h =>
    ⟨⟨h.1, old x.val x.property e (paintClass_sub A j h.1) h.2⟩, h.2⟩⟩

theorem paintClass_cut (L S : Finset V) (b c : ℕ)
    (op : Opposite G (paintClass A j) B L S)
    (zero : hits G S (paintClass A j ∩ B) = 0)
    (split : hits G L (paintClass A j ∩ B) = b + c) :
    A.coverage L j = A.coverage S j + (b + c) := by
  have cross := hits_opposite G L S (paintClass A j \ B)
    (fun e he => op e (mem_sdiff.mp he).1 (mem_sdiff.mp he).2)
  rw [← paintClass_hits, ← paintClass_hits, hits_split G L (paintClass A j) B,
    hits_split G S (paintClass A j) B, cross, zero, add_zero, split]

omit [DecidableEq E] in
theorem paintClass_offset (L S : Finset V) (b c k : ℕ)
    (eq : A.coverage L j = A.coverage S j + (b + c)) (count : L.card = S.card + k) :
    b + c + (L.filter fun x => ¬ A.hit j x).card = k + (S.filter fun x => ¬ A.hit j x).card := by
  have left := paintClass_misses A L j
  have right := paintClass_misses A S j
  rw [paintClass_hits, eq, count] at left
  rw [paintClass_hits] at right
  omega

end
end MultiTotal.Stage

import MultiTotalNext.RoundReserve

/-! Reserve estimates after deletions and restriction to actual edges.
Every edge internal to the test set is actual. Each deleted internal
edge can be charged to an incident vertex of that set. -/

namespace MultiTotal.Walk

open Finset
open scoped Classical

variable {V E : Type} [DecidableEq E] (G : Graph V E) (H R R' : Finset E)

theorem keep_count [Fintype E] (T : Finset V) {w a b : ℝ}
    (sub : R' ⊆ R) (cost : ∀ x, ((G.star (R \ R') x).card : ℝ) ≤ b)
    (inside : G.inside T ⊆ H)
    (close : |Factor.count G R T - w * Factor.count G univ T| ≤ a * T.card) :
    |Factor.count G (R' ∩ H) T - w * Factor.count G H T| ≤ (a + b) * T.card := by
  have kept : Factor.count G (R' ∩ H) T = Factor.count G R' T := by
    unfold Factor.count
    rw [inter_comm R' H, ← inter_assoc, inter_eq_left.mpr inside]
  have target : Factor.count G H T = Factor.count G univ T := by
    unfold Factor.count
    rw [inter_univ, inter_eq_left.mpr inside]
  have cover : G.inside T ∩ (R \ R') ⊆ T.biUnion (G.star (R \ R')) := by
    intro e he
    obtain ⟨hit, lost⟩ := mem_inter.mp he
    exact mem_biUnion.mpr ⟨G.a e, (mem_filter.mp hit).2.1, G.mem_star.mpr ⟨lost, Or.inl rfl⟩⟩
  have loss : Factor.count G (R \ R') T ≤ b * T.card := by
    unfold Factor.count
    calc
      _ ≤ ∑ x ∈ T, ((G.star (R \ R') x).card : ℝ) := by
        exact_mod_cast (card_le_card cover).trans card_biUnion_le
      _ ≤ ∑ _x ∈ T, b := sum_le_sum fun x _ => cost x
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have nn : 0 ≤ Factor.count G (R \ R') T := Nat.cast_nonneg _
  have split := Factor.count_sub G sub T
  obtain ⟨lo, hi⟩ := abs_le.mp close
  rw [kept, target, abs_le]
  constructor <;> linarith only [lo, hi, split, nn, loss]

theorem keep_degree {w b c : ℝ} (sub : R' ⊆ R)
    (cost : ∀ x, ((G.star (R \ R') x).card : ℝ) ≤ b)
    (initial : ∀ x, w * (G.star H x).card ≤ (G.star (R ∩ H) x).card + c) (x : V) :
    w * (G.star H x).card ≤ (G.star (R' ∩ H) x).card + (c + b) := by
  have smaller : (R ∩ H) \ (R' ∩ H) ⊆ R \ R' := by
    intro e he
    obtain ⟨h, miss⟩ := mem_sdiff.mp he
    obtain ⟨hr, hh⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨hr, fun h' => miss (mem_inter.mpr ⟨h', hh⟩)⟩
  have loss : ((G.star ((R ∩ H) \ (R' ∩ H)) x).card : ℝ) ≤ b :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ smaller))).trans (cost x)
  have old := initial x
  have split := Factor.star_sub G (inter_subset_inter sub (Subset.refl H)) x
  rw [← split, Nat.cast_add] at old
  linarith only [old, loss]

end MultiTotal.Walk

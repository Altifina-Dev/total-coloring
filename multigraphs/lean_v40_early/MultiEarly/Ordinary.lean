import MultiRecolor.OldChange
import MultiTransfer.CoreTotal

/-! A parity mismatch on an ordinary core was either present initially
or is witnessed by a terminal at one of the two switches. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C J : Type} [Fintype C]

private theorem mismatch_count (a b f g h : C → ℕ) (s : ℕ)
    (first : ∀ c, a c = 0 → g c = f c)
    (second : ∀ c, b c = 0 → h c = g c) :
    (univ.filter fun c => h c ≠ s).card ≤
      (univ.filter fun c => f c ≠ s).card + (∑ c, a c) + ∑ c, b c := by
  simp only [card_filter, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  have eq : a c = 0 → b c = 0 → h c = f c := fun x y =>
    (second c y).trans (first c x)
  split_ifs <;> omega

open private MultiTotal.Walk.terminal_partition from MultiRecolor.OldChange

variable [Fintype V] [DecidableEq V] [DecidableEq C] {G : Graph V E}
    {U Y Y' : C → Finset E} {A B : I → Finset V} {part : J → Finset V}
    {d n m : ℕ} {κ g δ : ℝ} {starts : C → Finset V}
    {x : Index starts → Pick V n} {K : Trial V C m → Prop}

theorem ordinary_count (first : Walk.TerminalCounts A B d κ g x)
    (parity : ∀ i, B i = ∅ → ∀ c, (terminals x (A i ∪ B i) c).card = 0 →
      ((A i).filter fun v => (G.star (Y c) v).Nonempty).card % 2 =
        ((A i).filter fun v => (G.star (U c) v).Nonempty).card % 2)
    (counts : VisitCounts (partSites I part) (coreSites J A B) (coreSize J A B d) δ d K)
    (last : ∀ i, B i = ∅ → ∀ c, ((testsAt m c (endsIn (A i ∪ B i))).filter K).card = 0 →
      ((A i).filter fun v => (G.star (Y' c) v).Nonempty).card % 2 =
        ((A i).filter fun v => (G.star (Y c) v).Nonempty).card % 2)
    (i : I) (ord : B i = ∅)
    (init : ((univ.filter fun c =>
      ((A i).filter fun v => (G.star (U c) v).Nonempty).card % 2 ≠ (A i).card % 2).card : ℝ)
        ≤ 1.4 * width (A i) (B i)) :
    ((univ.filter fun c =>
      ((A i).filter fun v => (G.star (Y' c) v).Nonempty).card % 2 ≠ (A i).card % 2).card : ℝ)
        ≤ (1.4 + κ + 4*δ) * width (A i) (B i) := by
  let parityAt (M : C → Finset E) (c : C) :=
    ((A i).filter fun v => (G.star (M c) v).Nonempty).card % 2
  have bound := mismatch_count (fun c => (terminals x (A i ∪ B i) c).card)
    (fun c => ((testsAt m c (endsIn (A i ∪ B i))).filter K).card)
    (parityAt U) (parityAt Y) (parityAt Y') ((A i).card % 2) (parity i ord) (last i ord)
  rw [MultiTotal.Walk.terminal_partition] at bound
  refine (Nat.cast_le.mpr bound).trans ?_
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum, add_mul, add_mul]
  exact add_le_add (add_le_add init (first i).2) (counts.total (.inr i)).le

end
end MultiTotal.Shortcut

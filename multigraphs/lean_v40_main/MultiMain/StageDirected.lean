import MultiTotalNext.RoundStageErase
import MultiTotalNext.ProtectReplace

/-! Simultaneous tests of directed erasures. A test reads a vertex
only through names available for selection there. Two opposite choices
of a parallel pair retain the actual names selected at each end. -/

namespace MultiTotal.Stage

open Finset TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E : Type} {G : Graph V E}

def enter (G : Graph V E) (B : Finset E) (Y : Finset V) (x : V) (e : E) : Prop :=
  e ∈ B ∧ G.other x e ∈ Y

def leave (B : Finset E) (Y : Finset V) (x : V) (e : E) : Prop :=
  e ∈ B ∧ x ∈ Y

theorem opposite_eq {x y : V} {e : E} (hx : G.Inc x e) (hy : G.Inc y e) (ne : y ≠ x) :
    G.other x e = y := by
  unfold Graph.other
  unfold Graph.Inc at hx hy
  split <;> grind

variable [Fintype V]

def tally (Q : V → Finset E) (w : V → E → Prop) : ℕ :=
  ∑ x, ((Q x).filter (w x)).card

def expected (S : V → Finset E) (m : V → ℕ) (b : ℝ) (w : V → E → Prop) : ℝ :=
  ∑ x, (m x : ℝ) / b * ((S x).filter (w x)).card

def Reads (S : V → Finset E) (w : V → E → Prop) (touch : Finset V) :=
  ∀ x, ∀ e ∈ S x, w x e → x ∈ touch

theorem incoming_tally [Fintype E] {Q : V → Finset E} {B : Finset E}
    (sub : ∀ x, Q x ⊆ G.star B x) (Y : Finset V) :
    ∑ y ∈ Y, (incoming G Q y).card ≤ tally Q (enter G B Y) := by
  let row (y x : V) := (Q x).filter fun e => e ∈ B ∧ G.other x e = y
  have bound (y : V) : (incoming G Q y).card ≤ ∑ x, (row y x).card := by
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := univ) (t := row y))
    intro e he
    obtain ⟨hit, x, ne, hx⟩ := mem_filter.mp he
    obtain ⟨hb, inc⟩ := G.mem_star.mp (sub x hx)
    exact mem_biUnion.mpr ⟨x, mem_univ _, mem_filter.mpr
      ⟨hx, hb, opposite_eq inc (G.mem_star.mp hit).2 ne.symm⟩⟩
  refine le_trans (sum_le_sum fun y _ => bound y) ?_
  rw [sum_comm, tally]
  apply sum_le_sum
  intro x _
  simp only [row, card_filter, enter]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  by_cases hb : e ∈ B <;> simp [hb]

omit [Fintype V] in
private theorem indicator (Q : V → Finset E) (w : V → E → Prop) (x : V) :
    (∑ e ∈ Q x, if w x e then (1:ℝ) else 0) = ((Q x).filter (w x)).card := by
  rw [← sum_filter]
  simp

/-- Selection from disjoint pools for the demands at a vertex. The
pool sizes use the surplus b beyond the number of requested names. -/
theorem directed (p : ℕ) (C : ℝ) (cp : 1 ≤ C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V E J : Type} [Fintype V] [Fintype E] [DecidableEq J]
        (S : V → Finset E) (m : V → ℕ) (b : ℝ), 0 < b →
      (∀ x, b + m x ≤ ((S x).card : ℝ)) → (∀ x, m x ≤ d) →
      ∀ (tests : Finset J) (touch : J → Finset V) (w : J → V → E → Prop) (a : J → ℝ),
      (∀ j ∈ tests, (touch j).card ≤ d^p) →
      (∀ x, (tests.filter fun j => x ∈ touch j).card ≤ d^p) →
      (∀ j ∈ tests, Reads S (w j) (touch j)) →
      (∀ j ∈ tests, expected S m b (w j) ≤ a j) → (∀ j ∈ tests, a j ≤ C*d) →
      ∃ Q : V → Finset E, (∀ x, Q x ⊆ S x ∧ (Q x).card = m x) ∧
        ∀ j ∈ tests, (tally Q (w j) : ℝ) ≤ a j + err d := by
  obtain ⟨D,go⟩ := Protect.replace p C cp 12 le_rfl
  refine ⟨D,?_⟩
  intro d hd V E J _ _ _ S m b bp room small tests touch w a size load read mean cap
  obtain ⟨Q,choices,cost⟩ := go d hd S m b bp room small tests touch
    (fun j x e => if w j x e then 1 else 0) (fun _ => False) a size load
    (by intros; split <;> norm_num) (fun j hj => by
      simp_rw [indicator]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans
        (mean j hj)) (by simpa using cap)
  refine ⟨Q, choices, fun j hj => ?_⟩
  have bound := cost j hj
  simp only [indicator, Protect.exchangeError, ↓reduceIte] at bound
  rw [tally, Nat.cast_sum]
  refine le_trans (le_of_eq (sum_subset (subset_univ (touch j)) ?_).symm) bound
  intro x _ out
  have empty : (Q x).filter (w j x) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨hx, hw⟩ := mem_filter.mp he
    exact out (read j hj x e ((choices x).1 hx) hw)
  simp [empty]

end
end MultiTotal.Stage

import MultiRounding.Finish
import MultiRounding.Scalar

/-! The threshold is chosen before the graph and its order. It
works for every finite family with the stated incidence exponent. -/

namespace MultiTotal.Rounding

open Finset TotalColoring TotalColoring.Round TotalColoring.Split
open scoped Classical
noncomputable section

def PickAt (d p μ N : ℕ) :=
  ∀ {V E C : Type} [Fintype V] [Fintype E] [Fintype C]
      [DecidableEq V] [DecidableEq E] [DecidableEq C]
      (G : Graph V E) (F : C → Finset E) (w : C → E → ℝ) (b : C → V → ℝ)
      (X : Finset V) (T : Finset (Finset V)) (W U : Finset (Finset E)),
    Fintype.card C ≤ d → (Pairwise fun i j => Disjoint (F i) (F j)) →
    (∀ x ∈ X, ∀ y ∈ X, (G.bundle x y).card ≤ μ) →
    (∀ c, Law G (F c) (w c) (b c)) →
    (∀ S ∈ T, S.card ≤ 1001 * (N * d)) →
    (∀ S ∈ T, goal b S ≤ 1001 * d) →
    (∀ x, (T.filter fun S => x ∈ S).card ≤ d^p) →
    (∀ R ∈ W, ∃ x, ∀ e ∈ R, G.Inc x e) →
    (∀ R ∈ W, R.card ≤ d) →
    (∀ x, (W.filter fun R => x ∈ scope G R).card ≤ d^p) →
    (∀ x, (U.filter fun R => x ∈ scope G R).card ≤ d^p) →
    (∀ R ∈ U, R.card ≤ d^p) →
    ∃ M : C → Finset E, (∀ c, M c ⊆ F c ∧ G.Matching (M c)) ∧
      (∀ S ∈ T, |(∑ c, losses (G.view (M c)) S) - goal b S| ≤ 17 * err d) ∧
      (∀ R ∈ W, |usage M R - target w R| ≤ 17 * err d) ∧
      (∀ R ∈ U, ∀ t : ℝ, 0 ≤ t → (∀ c, ((F c ∩ R).card:ℝ) ≤ t) →
        |usage M R - target w R| ≤ t * (17 * err d)) ∧
      ∀ S ⊆ X, S.card ≤ N * d →
        |((G.inside S ∩ univ.biUnion M).card:ℝ) - target w (G.inside S)| ≤
          7 * Real.sqrt N * eighth d * S.card

theorem pick (p μ N : ℕ) (mp : 1 ≤ μ) (np : 0 < N) :
    ∃ D : ℕ, ∀ d ≥ D, PickAt d p μ N := by
  let a := p+p+1
  obtain ⟨D, ready⟩ := TotalColoring.Round.ready (a+1) N (Nat.cast_pos.mpr np)
  obtain ⟨D', halve⟩ := Rounding.halving a μ mp
  refine ⟨max (max D D') (3003 * N), ?_⟩
  intro d hd V E C _ _ _ _ _ _ G F w b X T W U count disj mult laws small bound few
    stars size readers more limit
  obtain ⟨large, room⟩ := max_le_iff.mp hd
  have three : 3 ≤ d := by omega
  obtain ⟨B, sub, short, read, one, control⟩ :=
    scalar_tests G F W U three disj count stars size readers more limit
  let T' := MultiTotal.Round.tests T
  have conditions : Conditions G F b T' B X d a μ := by
    refine ⟨count,overlap_of_disjoint disj mult,?_,?_,MultiTotal.Round.singles T,?_,
      short,read,one⟩
    · intro S hs
      have inside : S.card ≤ 1001 * (N*d) := by
        rcases mem_union.mp hs with old | new
        · exact small S old
        obtain ⟨x, _, rfl⟩ := mem_image.mp new
        rw [card_singleton]
        have := Nat.le_mul_of_pos_left d np
        omega
      calc
        _ ≤ 3 * (1001 * (N * d)) := Nat.mul_le_mul_left _ inside
        _ = 3003 * N * d := by ring
        _ ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ room
    · intro x
      exact (MultiTotal.Round.enlarged_incidence few (by omega) x).trans
        (Nat.pow_le_pow_right (by omega) (by unfold a; omega))
    · intro S hs
      rcases mem_union.mp hs with old | new
      · exact bound S old
      obtain ⟨x, _, rfl⟩ := mem_image.mp new
      simp only [goal,sum_singleton]
      calc
        _ ≤ ∑ _c : C, (1:ℝ) := sum_le_sum fun c _ => (laws c).le_one x
        _ = Fintype.card C := by simp
        _ ≤ 1001 * (d:ℝ) := by
          have le : (Fintype.card C:ℝ) ≤ d := by exact_mod_cast count
          linarith only [le,Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨m, A, accurate⟩ := start_lists laws T' B X d N
  have halves (k : ℕ) (kp : 0 < k) : HalfAt (d*k) a μ :=
    halve _ ((le_max_right _ _).trans (large.trans (Nat.le_mul_of_pos_right _ kp)))
  obtain ⟨M, ok, miss, used, vol⟩ :=
    accurate.finish (ready d ((le_max_left _ _).trans large)) halves conditions
  refine ⟨M, ok, fun S hs => miss S (mem_union_left _ hs), fun R hr => used R (sub hr),
    control M w (fun c => (ok c).1) (fun c _ he => (laws c).outside he) used, ?_⟩
  intro S hs cap
  have pair : Pairwise fun i j => Disjoint (M i) (M j) :=
    fun i j ne => (disj ne).mono (ok i).1 (ok j).1
  rw [MultiTotal.Round.internal_sum G pair (fun c => (ok c).2)]
  exact vol S hs (by exact_mod_cast cap)

end
end MultiTotal.Rounding

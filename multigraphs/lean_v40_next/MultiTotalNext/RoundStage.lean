import MultiTotalNext.RoundWidth
import MultiTotalNext.RoundSpanning
import MultiTotalNext.RoundReserve
import TotalColoring.RoundScale

/-!
# One stage of Section 7

The width and threshold are independent of the order and number of
copies. Apply the numerical lemma of v66 RoundScale with two thirds
of the gap parameter. Named disjoint factors and the matching laws
supply all distributions used by the rounding theorem.
-/

namespace MultiTotal.Stage

open Finset Factor TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E C : Type} [Fintype E] [DecidableEq E] (G : Graph V E)
    {A H F : Finset E} {d N j t k r : ℕ} {β γ : ℝ}

def Gap (A : Finset E) (t n : ℕ) (g : ℝ) :=
  ∀ S : Finset V, S.card ≤ n → 2 * Factor.count G A S ≤ (1 - g) * t * S.card

theorem piece_gap {lab : V → E → Unit} (piece : Factor.Piece G lab H F j k N)
    (sub : H ⊆ A) (old : Gap G A t N (β / 6))
    (small : t ≤ 2 ^ j * (k + 2)) (nn : 0 ≤ β) (le : β ≤ 1)
    (budget : 2 + 43 * err k ≤ β / 12 * k) :
    Gap G F k N (β / 12) := by
  intro S hs
  have ts : (t : ℝ) ≤ (2 : ℝ) ^ j * (k + 2 : ℝ) := by exact_mod_cast small
  have parent : 2 * Factor.count G H S / 2 ^ j ≤ (1 - β / 6) * (k + 2 : ℝ) * S.card := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 2 * Factor.count G A S := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card (inter_subset_inter Subset.rfl sub))) (by norm_num)
      _ ≤ _ := old S hs
      _ ≤ (1 - β / 6) * (2 ^ j * (k + 2) : ℝ) * S.card := by
        have : 0 ≤ 1 - β / 6 := by linarith
        gcongr
      _ = _ := by ring
  have cost := mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg (α := ℝ) S.card)
  have change := (abs_le.mp (piece.dev S hs)).2
  rw [mul_div_assoc] at parent
  unfold Factor.count at parent ⊢
  linarith only [parent, cost, change, mul_nonneg nn (Nat.cast_nonneg (α := ℝ) S.card)]

private theorem weights [Fintype C] (H : Finset E) (F : C → Finset E) (a : ℝ)
    (cov : ∀ e, e ∈ H ↔ ∃ i, e ∈ F i)
    (disj : Pairwise fun i z => Disjoint (F i) (F z)) (S : Finset V) :
    (∑ e ∈ G.inside S, ∑ i, if e ∈ F i then a else 0) = a * Factor.count G H S := by
  have point (e : E) : (∑ i, if e ∈ F i then a else 0) = if e ∈ H then a else 0 := by
    by_cases h : e ∈ H
    · obtain ⟨i, hi⟩ := (cov e).mp h
      rw [sum_eq_single i]
      · simp [hi, h]
      · intro z _ ne
        exact ite_eq_right (fun hz => disjoint_left.mp (disj ne) hz hi)
      · simp
    · have off (i) : e ∉ F i := fun he => h ((cov e).mpr ⟨i, he⟩)
      simp [off, h]
  simp_rw [point]
  have eq : (G.inside S).filter (fun e => e ∈ H) = G.inside S ∩ H := by ext; simp
  rw [← sum_filter, eq, sum_const, nsmul_eq_mul, mul_comm, Factor.count]

omit [Fintype E] [DecidableEq E] in
private theorem enough (w : Width d j) (high : γ * d / 2 ≤ t) (gp : 0 < γ)
    (hi : t < 2 ^ j * (k + 2)) (kp : 0 < k) (bp : 0 < β) (le : β ≤ 1)
    (budget : 2 + 43 * err k ≤ β / 12 * k) :
    2 / (β / 12) + 2 ≤ (k : ℝ) ∧ γ * ticks d / 3 ≤ k := by
  have unit : 1 ≤ err k := by simpa [err] using err_mono kp
  have a : 2 / (β / 12) ≤ (k : ℝ) - 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [unit, le, budget]
  have b : 4 ≤ (k : ℝ) := by
    linarith only [unit, budget, mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℝ) k)]
  refine ⟨by linarith only [a], ?_⟩
  have lo : (t : ℝ) < ((2 ^ j : ℕ) : ℝ) * (k + 2 : ℝ) := by exact_mod_cast hi
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) by positivity)
  have nn := Nat.cast_nonneg (α := ℝ) (2 ^ j)
  linarith only [mul_le_mul_of_nonneg_left w.upper gp.le, high, lo,
    mul_le_mul_of_nonneg_left b nn]

def rate (n k : ℕ) : ℝ := (1 - (1:ℝ) / n) / k

structure Picked (A : Finset E) (T : Finset (Finset V)) (d N j t r : ℕ) (γ : ℝ)
    (M : Fin r → Finset E) : Prop where
  good : ∀ i, M i ⊆ A ∧ G.Matching (M i)
  sep : Pairwise fun i z => Disjoint (M i) (M z)
  misses : ∀ S ∈ T,
    |(∑ x ∈ S, (Round.missed G M x : ℝ)) - r * (S.card : ℝ) / ((N * d : ℕ) : ℝ)| ≤ 17 * err d
  density : ∃ (k : ℕ) (H : Finset E), 0 < k ∧ γ * ticks d / 3 ≤ k ∧
    2 ^ j * k ≤ t ∧ t < 2 ^ j * (k + 2) ∧ H ⊆ A ∧
    (∀ x, (G.star H x).card = 2 ^ j * k) ∧
    (r = 2 ^ j → ∀ S : Finset V, S.card ≤ N * d →
      |Factor.count G (univ.biUnion M) S - rate (N*d) k * Factor.count G H S| ≤
        7 * Real.sqrt N * (d : ℝ) ^ ((7 : ℝ) / 8) * S.card)

def Selects (d j N p : ℕ) (β γ : ℝ) :=
  ∀ t r : ℕ, γ * d / 2 ≤ t → t ≤ d → Even t → r ≤ 2 ^ j →
    ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Graph V E) (A : Finset E) (T : Finset (Finset V)), G.mu ≤ 2 →
      (∀ x, (G.star A x).card = t) → Gap G A t (N * d) (β / 6) →
      (∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p) →
      (∀ S ∈ T, S.card ≤ 1001 * (N * d)) →
      ∃ M : Fin r → Finset E, Picked G A T d N j t r γ M

theorem stage (p N : ℕ) (np : 0 < N) (β γ : ℝ) (bp : 0 < β) (le : β ≤ 1) (gp : 0 < γ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ j, Width d j → Selects d j N p β γ := by
  obtain ⟨B, divide⟩ := Factor.division Unit N (Nat.cast_pos.mpr np)
  obtain ⟨C, scale⟩ := TotalColoring.Round.scale (2 * β / 3) γ (by positivity) gp
  obtain ⟨D, round⟩ := Graph.round_matchings p N np
  refine ⟨max B (max C D), ?_⟩
  intro d hd j w t r high td even partialCount V E _ _ _ _ G A T mu reg gap few small
  obtain ⟨db, cd⟩ := max_le_iff.mp hd
  obtain ⟨dc, dd⟩ := max_le_iff.mp cd
  obtain ⟨k, ev, lo, hi⟩ := TotalColoring.Round.even_floor t j
  obtain ⟨lg, kp, budget⟩ := scale d dc _ _ k w.logs high hi.le
  rw [show 2 * β / 3 / 8 = β / 12 by ring] at budget
  obtain ⟨bound, lower⟩ := enough w high gp hi kp bp le budget
  obtain ⟨H, sub, rh⟩ := Factor.trim G reg even (ev.mul_left _) lo
  have cap : ((N * d : ℕ) : ℝ) ≤ (N : ℝ) * d := by rw [Nat.cast_mul]
  obtain ⟨C', inst, F, card, part, cov, sep⟩ :=
    Factor.Divides.many (divide d db) cap j kp ev lg (lo.trans td) G rh (fun _ _ => ())
  let e := (Fintype.equivFinOfCardEq card).symm
  let u (i : Fin r) := e (Fin.castLE partialCount i)
  have inj : Function.Injective u := fun i z eq =>
    Fin.ext (congrArg (fun w : Fin (2 ^ j) => w.val) (e.injective eq))
  have apart : Pairwise (fun i z => Disjoint ((F ∘ u) i) ((F ∘ u) z)) :=
    fun _ _ ne => sep (inj.ne ne)
  have pos := Nat.mul_pos np w.dp
  obtain ⟨M, ok, miss, vol⟩ := round d dd _ pos le_rfl G (F ∘ u)
    (fun i x => if x ∈ (F ∘ u) i then rate (N*d) k else 0) T
    (by simpa using partialCount.trans w.small) mu apart
    (fun i => G.uniform_law _ (part (u i)).reg mu pos (by positivity) bound
      (piece_gap G (part (u i)) sub gap hi.le bp.le le budget)) few small
  refine ⟨M, ?_, fun _ _ ne => (apart ne).mono (ok _).1 (ok _).1, ?_,
    k, H, kp, lower, lo, hi, sub, rh, ?_⟩
  · intro i
    exact ⟨fun x hx => sub ((cov x).mpr ⟨u i, (ok i).1 hx⟩), (ok i).2⟩
  · intro S hs
    simpa only [Fintype.card_fin, err] using miss S hs
  · intro full S hs
    have surj : Function.Surjective u := by
      subst r
      exact e.surjective
    have cover (x) : x ∈ H ↔ ∃ i, x ∈ (F ∘ u) i := by
      rw [cov]
      constructor
      · rintro ⟨z, hz⟩
        obtain ⟨i, rfl⟩ := surj z
        exact ⟨i, hz⟩
      · exact fun ⟨i, hi⟩ => ⟨u i, hi⟩
    have result := vol S hs
    rw [weights G H (F ∘ u) _ cover apart S] at result
    exact result

end
end MultiTotal.Stage

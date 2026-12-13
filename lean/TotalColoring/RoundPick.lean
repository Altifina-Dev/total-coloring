import TotalColoring.RoundFinish
import TotalColoring.RoundStage
import TotalColoring.RoundUnite

/-! A stage can stop at any prescribed number of colors up to its
width. A full stage also controls the density of every small set. -/

namespace TotalColoring.Round

open Finset Split
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {d p N j t r : ℕ} {β L : ℝ} {G : SimpleGraph V} {T : Finset (Finset V)}

structure Family (T : Finset (Finset V)) (d p N : ℕ) : Prop where
  few : ∀ x, (T.filter fun S => x ∈ S).card ≤ d ^ p
  singles : ∀ x, {x} ∈ T
  size : ∀ S ∈ T, S.card ≤ 1001 * N
  small : ∀ S ∈ T, 3 * S.card ≤ d ^ 2

def Picked (G : SimpleGraph V) (T : Finset (Finset V)) (d N j t r : ℕ) (L : ℝ)
    (J : Fin r → SimpleGraph V) :=
  (∀ i, J i ≤ G ∧ Thin (J i)) ∧ (Pairwise fun i z => Disjoint (J i) (J z)) ∧
  (∀ S ∈ T, |(∑ i, losses (J i) S) - (r : ℝ) * (S.card / (N : ℝ))| ≤ 17 * err d) ∧
  ∃ (k : ℕ) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
    0 < k ∧ 2 ^ j * k ≤ t ∧ t < 2 ^ j * (k + 2) ∧ H ≤ G ∧ H.IsRegularOfDegree (2 ^ j * k) ∧
    (r = 2 ^ j → ∀ S : Finset V, S.card ≤ N →
      |(∑ i, edges (J i) S) - ((1 - (1:ℝ) / N) / k) * edges H S| ≤
        7 * Real.sqrt L * eighth d * S.card)

theorem pick (prep : Start G j t N β) (h : Ready d p L) (tests : Family T d p N)
    (np : 0 < N) (cap : (N : ℝ) ≤ L * d) (width : 2 ^ j ≤ d) (le : r ≤ 2 ^ j) :
    ∃ J : Fin r → SimpleGraph V, Picked G T d N j t r L J := by
  obtain ⟨k, H, dh, C, inst, F, df, _, pos, lo, hi, sub, reg, card, _, cov, sep, lists⟩ := prep
  let e := (Fintype.equivFinOfCardEq card).symm
  let u (i : Fin r) := e (Fin.castLE le i)
  have inj : Function.Injective u := fun i z eq =>
    Fin.ext (congrArg (fun w : Fin (2 ^ j) => w.val) (e.injective eq))
  have apart : Pairwise (fun i z => Disjoint ((F ∘ u) i) ((F ∘ u) z)) :=
    fun _ _ ne => sep (inj.ne ne)
  have limit (S) (hs : S ∈ T) : goalMiss (Fin r) (1 / (N : ℝ)) S ≤ 1001 * d := by
    have size : (S.card : ℝ) ≤ 1001 * N := by exact_mod_cast tests.size S hs
    have frac : (1 / (N : ℝ)) * S.card ≤ 1001 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      exact size
    rw [goalMiss, Fintype.card_fin, mul_comm 1001]
    exact mul_le_mul (Nat.cast_le.mpr (le.trans width)) frac (by positivity) (by positivity)
  have approx (ε : ℝ) (eps : 0 < ε) : ∃ n : ℕ, ∀ m ≥ n,
      ∃ M : Fin r → Fin (2 ^ m) → SimpleGraph V,
      ∀ i, ListBounds ((F ∘ u) i) m ((1 - (1:ℝ) / N) / k) (1 / (N : ℝ)) ε (M i) := by
    obtain ⟨n, ok⟩ := lists ε eps
    refine ⟨n, ?_⟩
    intro m hm
    obtain ⟨M, good⟩ := ok m hm
    exact ⟨M ∘ u, fun i => good (u i)⟩
  obtain ⟨J, good, miss, internal⟩ := h.round (by simpa using le.trans width)
    apart tests.small tests.few tests.singles limit approx
  refine ⟨J, ?_, ?_, ?_, k, H, dh, pos, lo, hi, sub, reg, ?_⟩
  · intro i
    exact ⟨fun x y adj => sub ((cov x y).mpr ⟨u i, (good i).1 adj⟩), (good i).2⟩
  · exact fun i z ne => (apart ne).mono (good i).1 (good z).1
  · intro S hs
    simpa only [goalMiss, Fintype.card_fin, div_mul_eq_mul_div, one_mul] using miss S hs
  · intro full S hs
    have result := internal S ((Nat.cast_le.mpr hs).trans cap)
    have cover (x y) : H.Adj x y ↔ ∃ i, ((F ∘ u) i).Adj x y := by
      rw [cov]
      constructor
      · rintro ⟨z, hz⟩
        have surj : Function.Surjective u := by
          subst r
          exact e.surjective
        obtain ⟨i, rfl⟩ := surj z
        exact ⟨i, hz⟩
      · exact fun ⟨i, hi⟩ => ⟨u i, hi⟩
    rw [edges_union H (F ∘ u) cover apart S, mul_sum]
    exact result

end
end TotalColoring.Round

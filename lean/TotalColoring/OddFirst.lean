import TotalColoring.OddHalve
import TotalColoring.OddVizing

/-! For the first matching on the odd host it suffices to control
misses. Begin with a power-of-two subset of the Vizing palette and
keep a single half at each division. The errors form a geometric sum.
This argument makes no assertion about edge marginals. -/

namespace TotalColoring.EvenHost

open Finset Oriented.System
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {L : ℝ} (D : Sampling d L) (hL : 1 ≤ L) (reg : G.IsRegularOfDegree d)

include D hL reg

theorem Sampling.to_one (n : ℕ) (M : Classes G (Fin (2 ^ n))) (one : single M)
    (bound : ∀ x, ((missed M ∩ G.neighborFinset x).card : ℝ) ≤
      2 * error d + 2 ^ (n + 1)) :
    ∃ N : Classes G (Fin 1), ∀ x, ((missed N ∩ G.neighborFinset x).card : ℝ) ≤
      2 * error d + 2 := by
  induction n with
  | zero => exact ⟨M, fun x => by simpa using bound x⟩
  | succ n ih =>
    let pair : Fin (2 ^ (n+1)) ≃ Fin (2 ^ n) × Bool :=
      Fintype.equivOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_bool, pow_succ])
    obtain ⟨N, thin, step⟩ := D.halve_good hL reg M one pair
    refine ih N thin (fun x => (step x).trans ?_)
    have up := bound x
    rw [pow_succ _ (n + 1)] at up
    linarith only [up]

theorem Sampling.first_matching (hd : 1 ≤ d) :
    ∃ (M : SimpleGraph V) (_ : DecidableRel M.Adj) (X : Finset V), M ≤ G ∧
      (∀ x, M.degree x = if x ∈ X then 0 else 1) ∧
      ∀ x, ((X ∩ G.neighborFinset x).card : ℝ) ≤ 4 * error d := by
  obtain ⟨n, big, A, thin⟩ := start G reg
  have large : 1 ≤ error d :=
    Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
  have bound (x) : ((missed A ∩ G.neighborFinset x).card : ℝ) ≤
      2 * error d + 2 ^ (n + 1) := by
    have le : (missed A ∩ G.neighborFinset x).card ≤ 2 ^ (n + 1) :=
      (card_le_card inter_subset_right).trans ((G.card_neighborFinset_eq_degree x).trans_le
        ((reg x).trans_le big.le))
    exact le_trans (by exact_mod_cast le :
      ((missed A ∩ G.neighborFinset x).card : ℝ) ≤ 2 ^ (n + 1))
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨N, small⟩ := D.to_one hL reg n A thin bound
  obtain ⟨M, dec, sub, deg⟩ := end_matching N
  exact ⟨M, dec, missed N, sub, deg, fun x => (small x).trans (by linarith only [large])⟩

end
end TotalColoring.EvenHost

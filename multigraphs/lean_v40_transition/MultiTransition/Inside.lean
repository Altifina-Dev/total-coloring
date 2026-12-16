import MultiFactors.Estimates
import MultiFactors.Changes
import MultiEntry.Induced

/-! Pool the temporary factors before comparing induced edge counts.
The trim then contributes a single discrepancy, and the factor 1 - 1/n
in the selection law costs at most one unit per tested vertex. -/

namespace MultiTotal.Transition

open Finset Division Factor TotalColoring.Split TotalColoring.Round
open scoped Classical

variable {V E J C : Type} [DecidableEq E] {G : Graph V E} {A B M : Finset E}

theorem inside_sub (G : Graph V E) (S : Finset V) (sub : M ⊆ A) :
    mass (A \ M) (inSet G S) = mass A (inSet G S) - mass M (inSet G S) := by
  have eq := mass_union (apart_diff A M) (inSet G S)
  rw [union_sdiff_of_subset sub] at eq
  linarith only [eq]

variable [Fintype V] {p q k g D n : ℕ} {P : Plan G J p} {z : ℝ}

theorem inside_pool (S : Finset V) (sub : S ⊆ P.X) (size : S.card ≤ n)
    (trim : P.Good A B g (q*k) n z) (kp : 0 < k) (gp : 0 < g) (gd : g ≤ D)
    (qn : q ≤ n) (np : 0 < n) (cap : ∀ x, (G.star A x).card ≤ g) :
    |(1-1/(n:ℝ))/k * mass B (inSet G S) - (q:ℝ)/g * mass A (inSet G S)| ≤
      (3*err D+1)*S.card := by
  have en : 0 ≤ 3 * err g * S.card := by unfold err; positivity
  have pooled := pool_error (r := (1-1/(n:ℝ))/k) kp gp np en rfl
    (trim.induced S sub size)
  have old := Entry.mass_upper G (u := (g:ℝ)) (fun x => Nat.cast_le.mpr (cap x)) S
  have bias : (q:ℝ)*|mass A (inSet G S)|/(n*g) ≤ S.card := by
    rw [abs_of_nonneg (mass_nn _ _),div_le_iff₀ (by positivity)]
    exact (mul_le_mul (Nat.cast_le.mpr qn) old (mass_nn _ _) (Nat.cast_nonneg _)).trans_eq
      (by ring)
  have one : (1:ℝ) ≤ k := by exact_mod_cast kp
  have cost : 3 * err g * S.card / k ≤ 3 * err D * S.card :=
    (div_le_self en one).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (err_mono gd) (by norm_num)) (Nat.cast_nonneg _))
  exact pooled.trans ((add_le_add cost bias).trans_eq (by ring))

variable [DecidableEq V] [Fintype E] {T : Frame P C} {N : ℕ}
    {F : Fin q → Finset E} {H : Finset (Finset V)} {W U : Finset (Finset E)}

theorem inside_selection (s : T.Selection F k N H W U) (h : T.Supply A F k)
    (S : Finset V) (sub : S ⊆ P.X) (size : S.card ≤ T.n) (sz : T.n = N*T.D)
    (trim : P.Good A (univ.biUnion F) g (q*k) T.n z) (kp : 0 < k) (gp : 0 < g)
    (gd : g ≤ T.D) (qn : q ≤ T.n) (np : 0 < T.n) (cap : ∀ x, (G.star A x).card ≤ g) :
    |mass (univ.biUnion s.kept) (inSet G S) - (q:ℝ)/g * mass A (inSet G S)| ≤
      (7*Real.sqrt N*eighth T.D + (3*err T.D+1))*S.card := by
  have mean := inside_pool S sub size trim kp gp gd qn np cap
  have sel := s.inside h sub (size.trans_eq sz)
  rw [← mass_card,← mass_card] at sel
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add sel mean)

end MultiTotal.Transition

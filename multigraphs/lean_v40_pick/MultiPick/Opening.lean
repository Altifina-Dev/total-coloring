import MultiSelected.Inputs
import MultiPick.Open
import MultiPick.Support
import MultiPick.Groups

/-! Opening bounds for the original parts and all mixed cores. -/

namespace MultiTotal.Shortcut

open Walk Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d N μ : ℕ} {u z γ η t l τ₁ τ : ℝ} {X : System C S m (τ₁/d) τ} {D : V → ℝ}
    (spec : Shortcut.PathEstimates G U R A B S u z γ d μ X)
    (p : Data G R A B S d γ u l μ)
    (total : ∀ i, ∑ y ∈ A i ∪ B i, ((G.star R y).card:ℝ) / u ≤ 4*η*d)
    (small : 4*η ≤ 8*(1/(10*(μ:ℝ)))*z)
    (upper : ∀ i, ((A i ∪ B i).card:ℝ) ≤ ((N:ℝ)+2)*d)
    (degree : ∀ x, (G.star R x).card ≤ d)

variable {J : Type} [Fintype J] (part : J → Finset V)


variable {Z : Type} [Fintype Z] {H : SimpleGraph Z} [DecidableRel H.Adj]
    {O : Finset Z} {L : Finset (Finset Z)} {j : Z ↪ V} {w θ b₀ δ : ℝ} {a : ℕ}
    (link : X.Multilink H O L j w θ b₀) (T : (X.multiMenu link).Parameters a)

open TotalColoring.Selection

include spec p total small upper degree in
set_option maxHeartbeats 1700000 in
theorem PathEstimates.openings
    (np : 1 ≤ N) (rd : Fintype.card C ≤ d)
    (size : ∀ i, ((part i).card : ℝ) ≤ 4002*(N:ℝ)*d)
    (few : Pairwise fun i j => Disjoint (part i) (part j))
    (tp : 0 ≤ z) (budget : lambdaBeta T.epsilon T.gamma*z ≤ (δ/μ)/20) :
    X.MultiOpenBounds link T (openPaths (partSites I part) (coreSites J A B) m)
      (openCount d δ (coreSize J A B d)) (openMean N (lambdaBeta T.epsilon T.gamma) m) (δ/μ/2)
      (⌈4002*(N:ℝ)*d⌉₊ * (Fintype.card C * routeCap m ((1+⌈(N:ℝ)+2⌉₊)*d))) (2*(2*m+4)+2) := by
  refine X.mixed_open_bounds link T p.mp _ _ _ (by exact_mod_cast np) rd (spec.support_of_reserve p upper degree)
    ?_ ?_ (part_once part few) (p.zones.core_once J) ?_ ?_ ?_ ?_ (by rwa [spec.names.1])
    (by rwa [spec.names.1])
  · rintro (i|i)
    · exact size i
    · simp only [partSites,Sum.elim_inr,card_empty,Nat.cast_zero]
      positivity
  · rintro (i|i)
    · simp only [coreSites,Sum.elim_inl,card_empty,Nat.cast_zero]
      positivity
    · exact Shortcut.core_size np upper i
  · rintro (i|i)
    · exact disjoint_left.mpr fun _ hv _ => notMem_empty _ hv
    · exact disjoint_left.mpr fun x hx hS => p.zones.out x hS i hx
  · rintro (i|i)
    · exact mul_le_mul_of_nonneg_right
        ((by norm_num : (0.49:ℝ) ≤ 1).trans (Nat.one_le_cast.mpr p.mp)) (Nat.cast_nonneg _)
    · have mp : 0 < (μ:ℝ) := Nat.cast_pos.mpr p.mp
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.size i) mp.le)
      rw [show (μ:ℝ) * (8*(1/(10*(μ:ℝ)))*d) = 0.8*d by field_simp; ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  · rintro (i|i)
    · simp only [coreSites,coreSize,Sum.elim_inl,card_empty,Nat.cast_zero]
      positivity
    · exact p.zones.widthSize i
  · rintro (i|i) c
    · simp only [coreSites,coreSize,Sum.elim_inl,sum_empty]
      exact mul_nonneg (X.kernels c).factor_nn (Nat.cast_nonneg _)
    · exact spec.widthRow p total small i c

end
end MultiTotal.Shortcut

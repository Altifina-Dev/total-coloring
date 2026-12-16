import MultiSelected.Inputs

/-! Opening bounds for the original parts and all paired cores. -/

namespace MultiTotal.Walk

open Finset TotalColoring.Oriented TotalColoring.Oriented.System TotalColoring.Flow
open scoped Classical
noncomputable section

variable {V E I C : Type} [Fintype V] [Fintype I] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {G : Graph V E} {R F : Finset E}
    {U : C → Finset E} {A B : I → Finset V} {S : Finset V}
    {m d N : ℕ} {u z γ η t l τ₁ τ : ℝ} {X : System C S m (τ₁/d) τ} {D : V → ℝ}
    (spec : PathEstimates G U R F A B S u z γ d X)
    (p : ReserveData G R D A B S d N γ η u t l) (small : 4*η ≤ 0.49*z)

variable {J : Type} [Fintype J] (part : J → Finset V)


variable {Z : Type} [Fintype Z] {H : SimpleGraph Z} [DecidableRel H.Adj]
    {O : Finset Z} {L : Finset (Finset Z)} {j : Z ↪ V} {w θ b₀ δ : ℝ} {a : ℕ}
    (link : X.Multilink H O L j w θ b₀) (T : (X.multiMenu link).Parameters a)

open TotalColoring.Selection

include spec p small in
set_option maxHeartbeats 1700000 in
theorem PathEstimates.openings
    (np : 1 ≤ N) (rd : Fintype.card C ≤ d)
    (size : ∀ i, ((part i).card : ℝ) ≤ 4002*(N:ℝ)*d)
    (few : Pairwise fun i j => Disjoint (part i) (part j))
    (tp : 0 ≤ z) (budget : lambdaBeta T.epsilon T.gamma*z ≤ δ/20) :
    X.MultiOpenBounds link T (openPaths (partSites I part) (coreSites J A B) m)
      (openCount d δ (coreSize J A B d)) (openMean N (lambdaBeta T.epsilon T.gamma) m) (δ/2)
      (⌈4002*(N:ℝ)*d⌉₊ * (Fintype.card C * routeCap m ((1+⌈(N:ℝ)+2⌉₊)*d))) (2*(2*m+4)+2) := by
  refine X.multi_open_bounds link T _ _ _ (by exact_mod_cast np) rd (spec.support p)
    ?_ ?_ (part_once part few) (p.zones.core_once J) ?_ ?_ ?_ ?_ (by rwa [spec.names.1])
    (by rwa [spec.names.1])
  · rintro (i|i)
    · exact size i
    · simp only [partSites,Sum.elim_inr,card_empty,Nat.cast_zero]
      positivity
  · rintro (i|i)
    · simp only [coreSites,Sum.elim_inl,card_empty,Nat.cast_zero]
      positivity
    · exact p.core_size np i
  · rintro (i|i)
    · exact disjoint_left.mpr fun _ hv _ => notMem_empty _ hv
    · exact disjoint_left.mpr fun x hx hS => p.zones.out x hS i hx
  · rintro (i|i)
    · exact mul_le_of_le_one_left (Nat.cast_nonneg d) (by norm_num)
    · exact (p.pairs i).size
  · rintro (i|i)
    · simp only [coreSites,coreSize,Sum.elim_inl,card_empty,Nat.cast_zero]
      positivity
    · exact p.zones.widthSize i
  · rintro (i|i) c
    · simp only [coreSites,coreSize,Sum.elim_inl,sum_empty]
      exact mul_nonneg (X.kernels c).factor_nn (Nat.cast_nonneg _)
    · exact spec.widthRow p small i c

end
end MultiTotal.Walk

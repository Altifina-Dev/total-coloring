import MultiFactors.Round
import MultiFactors.Pool
import MultiFactors.ExtractInside

/-! Estimates after discarding the private auxiliary pairs. The
expectations on the old names use only their union across factors. -/

namespace MultiTotal.Division.Frame.Selection

open Finset Distribution Distribution.Layer Rounding TotalColoring.Round TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E] {T : Frame P C}
    {k n N : ℕ} {A : Finset E} {F : Fin n → Finset E}
    {H : Finset (Finset V)} {W U : Finset (Finset E)}
    (s : T.Selection F k N H W U)

theorem expectation (h : T.Supply A F k) (R : Finset E) :
    target s.w (R.map Function.Embedding.inl) =
      (1-1/(T.n:ℝ))/k * (R ∩ univ.biUnion F).card := by
  rw [pool_target G (T.layers F k) s.law R s.w s.agree]
  exact pool_weights (T.layers F k) h.disjoint (fun _ => rfl) R

theorem missed (h : T.Supply A F k) {S : Finset V} (hs : S ∈ H) (sub : S ⊆ P.X ∪ P.W) :
    |(∑ c, losses (G.view (s.kept c)) S) - n * ((S.card:ℝ)/T.n)| ≤ 17 * err T.D := by
  have reg : ∀ c, S ⊆ (T.layers F k c).M := fun _ => sub
  have miss := s.rounded.miss S hs
  have eq : goal (fun c => (s.law c).m) S = n * ((S.card:ℝ)/T.n) := by
    unfold goal
    rw [sum_congr rfl (fun c _ => regular_miss (P := T.layers F k c) (s.law c).assigned (reg c))]
    change (∑ _ : Fin n, (S.card:ℝ)/T.n) = _
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [eq,sum_congr rfl (fun c _ => retained_losses G (T.layers F k)
    s.law s.M h.base S reg c)] at miss
  exact miss

theorem usage_bound (h : T.Supply A F k) {R : Finset E} (hr : R ∈ W) :
    |usage s.kept R - (1-1/(T.n:ℝ))/k * (R ∩ univ.biUnion F).card| ≤ 17 * err T.D := by
  have bound := s.rounded.use _ (lift_mem G (T.layers F k) s.law W hr)
  rw [retained_usage G (T.layers F k) s.law s.M R,s.expectation h R] at bound
  exact bound

theorem inside (h : T.Supply A F k) {S : Finset V} (sub : S ⊆ P.X) (size : S.card ≤ N*T.D) :
    |((G.inside S ∩ univ.biUnion s.kept).card:ℝ) -
      (1-1/(T.n:ℝ))/k * (G.inside S ∩ univ.biUnion F).card| ≤
      7 * Real.sqrt N * eighth T.D * S.card := by
  have reg : ∀ c, S ⊆ (T.layers F k c).M := fun _ => sub.trans subset_union_left
  have bound := s.rounded.induced S sub size
  rw [retained_inside G (T.layers F k) s.law s.M h.base S reg,
    pool_inside G (T.layers F k) s.law h.base S reg,s.expectation h] at bound
  exact bound

theorem cut_bound (h : T.Supply A F k) {R : Finset E} (hr : R ∈ U) {t : ℝ} (tn : 0 ≤ t)
    (cap : ∀ c, ((F c ∩ R).card:ℝ) ≤ 2*k*(1+t)) :
    |usage s.kept R - (1-1/(T.n:ℝ))/k * (R ∩ univ.biUnion F).card| ≤
      44 * k * (1+t) * err T.D := by
  have bound := s.rounded.cut _ (lift_mem G (T.layers F k) s.law U hr) k t tn (by
    intro c
    rw [available_inter G (T.layers F k) s.law c R]
    exact cap c)
  rw [retained_usage G (T.layers F k) s.law s.M R,s.expectation h R] at bound
  exact bound

end
end MultiTotal.Division.Frame.Selection

import MultiExpand.Painting
import MultiExpand.Names

/-! Form the tests on the expanded vertices and balance the
compressed graph. The selected coloring gives both the estimates
on the compressed shores and the energy estimates on the actual
live vertices. -/

namespace MultiTotal.Expand

open Finset Graph Walk GroupBalance TotalColoring.StoppedWalk
open scoped Classical
noncomputable section

variable {V E W F I Z : Type} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    [Fintype I] [Fintype Z] [DecidableEq V] [DecidableEq W] [DecidableEq E]
    {G : Graph V E} {H : Graph W F} {S : Finset V} {f : V → W} {r : ℕ}
    {K : Finset F} {j : ↥K ↪ E} {R : Finset E} {A B : I → Finset V}
    {γ u l L η b κ : ℝ} {μ d a N : ℕ} {e : V → Option I}

local notation "Q" => Shortcut.reserve A B (actual G R u)
local notation "g" => (γ/(μ:ℝ))
local notation "weight" => importance (Q) e d a g L

set_option maxHeartbeats 2300000 in
theorem balance (p : Shortcut.Data G R A B S d γ u l μ)
    (names : Names G H f K j)
    (iso : ∀ x ∈ S, ∀ y, f y = f x → y = x)
    (live : ∀ x ∈ S, ∀ i, H.Inc (f x) i → i ∈ K)
    (D : Graph W Z) (Y : H.Painting (Fin r)) (P : PairedParts W) (sides : Finset (Finset W))
    (out : ∀ x ∈ S.image f, ∀ T ∈ P.blocks, x ∉ T)
    (half : d ≤ 2*r) (inside : ∀ T ∈ sides, T ⊆ S.image f)
    (host : ∀ x ∈ S.image f, D.deg x ≤ d) (sep : (sides : Set (Finset W)).PairwiseDisjoint id)
    (parts : ∀ T ∈ sides, (∑ x ∈ T, (Y.freeCount x : ℝ)) ≤ (1100+4100/γ)*d)
    (near : ∀ y, (∑ x ∈ neighbors D (S.image f) y, (Y.freeCount x : ℝ)) ≤ (100+100/γ)*d/N)
    (np : 0 < N) (large : GroupBalance.Scale N d γ η b)
    (lp : 0 < L) (hp : 0 < a) (big : 1000*μ*(1+L)/γ^2 ≤ N)
    (ret : ∀ x ∈ S, e x = none → ((Q) ^ (2*a)) x x ≤ 1/(L*d))
    (old : ∀ x, ∃ T : Finset V, T ⊆ S ∧ (∀ y ∈ S, actual G R u x y ≠ 0 → y ∈ T) ∧
      (∑ y ∈ T, (Y.freeCount (f y):ℝ)) ≤ (100+100/γ)*d/N)
    (few : ∀ x ∈ S, (Y.freeCount (f x):ℝ) ≤ Stage.allowance d)
    (rare : ∀ i, ∑ y ∈ S.filter (fun y => e y = some i), (Y.freeCount (f y):ℝ) ≤
      κ*(1/(10*(μ:ℝ)))*d) (cap : κ*(1/(10*(μ:ℝ))) ≤ 1) :
    ∃ B' : H.Painting (Fin r),
      Balanced D (S.image f) sides Y P (lift S f (weight)) d γ η b B' ∧
      ∃ Y' : (G.spanning (colors (classes K j B'))).Painting (Fin r),
        (∀ c, ∀ x ∈ S, (G.star (classes K j B' c) x).Nonempty ↔ Y'.hit c x) ∧
        (∀ x ∈ S, (Y'.freeCount x : ℝ) ≤ Stage.allowance d) ∧
        (∀ i, ∑ y ∈ S.filter (fun y => e y = some i), (Y'.freeCount y:ℝ) ≤
          κ*(1/(10*(μ:ℝ)))*d) ∧
        ∀ c, Energy (Q) (S.filter fun x => ¬ Y'.hit c x ∧ e x = none) a d (10^8) g L ∧
          ∀ i, ((S.filter fun x => ¬ Y'.hit c x ∧ e x = some i).card:ℝ) ≤ 2*10^8 := by
  have inj : Set.InjOn f (↑S : Set V) := fun x hx y _ eq => (iso x hx y eq.symm).symm
  have test := p.weight_test (fun x => Y.freeCount (f x)) e lp hp big ret old
    (fun i => (rare i).trans (mul_le_of_le_one_left p.dp.le cap))
  obtain ⟨B',good⟩ := lemma_14_6 D (S.image f) sides Y P (lift S f (weight)) out half inside
    host sep parts near np p.gp large (lift_test (a := Y.freeCount) inj test)
  obtain ⟨Y',hit,free,spread⟩ := expanded_rows p lp inj e B' good.spread
    (fun c x hx => names.hit B' iso live x hx c) (names.matching B') (separate K j B')
  have same (x) (hx : x ∈ S) := (free x hx).trans (good.fixed _)
  refine ⟨B',good,Y',hit,fun x hx => (same x hx).symm ▸ few x hx,?_,spread⟩
  intro i
  exact le_trans (sum_le_sum fun y hy => (Nat.cast_inj.mpr (same y (mem_filter.mp hy).1)).le)
    (rare i)

end
end MultiTotal.Expand

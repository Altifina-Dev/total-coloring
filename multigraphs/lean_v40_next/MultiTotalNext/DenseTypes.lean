import MultiTotalNext.DenseInduced
import MultiTotalNext.DensePack

/-! Lemma 6.2. A competitor has two equal or disjoint sides. The graph H
witnesses the walk condition using only occupied pairs. The degree condition
counts every original edge name. The walk bound uses the whole ambient
set U, which is at least as large as either side. -/

namespace MultiTotal.Graph

open Finset Overfull.Partition Overfull.DoubleCover Overfull.V64
open Overfull.V64.WeightedPartition Overfull.V64.WidePartition
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E)

structure Typed (D n j : ℕ) (α : ℕ → ℝ) (U : Finset V)
    (W : Finset (U × Bool)) (H : SimpleGraph U) (L : ℕ) : Prop where
  shape : flip ⁻¹' (W : Set (U × Bool)) = W ∨ Disjoint (W : Set (U × Bool)) (flip ⁻¹' W)
  both : ∀ b, 0 < (baseSide W b).card
  length : 3 ≤ L ∧ L ≤ j ∧ Odd L
  supported : ∀ x y, H.Adj x y → 0 < (G.bundle x.val y.val).card
  degree : ∀ b, ∀ u ∈ baseSide W b,
    (1 - min (1/(n:ℝ)) (α j))*D ≤ ∑ v ∈ baseSide W (!b), ((G.bundle u.val v.val).card : ℝ)
  ordinary : flip ⁻¹' (W : Set (U × Bool)) = W → ∀ u v : shore (↑W : Set (U × Bool)) false,
    (U.card : ℝ)^(L-1)/j ≤ ((H.induce (shore (↑W : Set (U × Bool)) false)).finsetWalkLength L u v).card
  bipartite : Disjoint (W : Set (U × Bool)) (flip ⁻¹' W) → ∀
    (u : shore (↑W : Set (U × Bool)) false) (v : shore (↑W : Set (U × Bool)) true),
    (U.card : ℝ)^(L-1)/j ≤ ((crossingGraph H
      (shore (↑W : Set (U × Bool)) false) (shore (↑W : Set (U × Bool)) true)).finsetWalkLength
        L ⟨u.val,Or.inl u.property⟩ ⟨v.val,Or.inr v.property⟩).card

def Competitor (D n N J : ℕ) (α : ℕ → ℝ) (S : Finset V) : Prop :=
  ∃ (U : Finset V) (W : Finset (U × Bool)) (H : SimpleGraph U) (L j : ℕ),
    U.card ≤ N*D ∧ j ≤ J ∧ G.Typed D n j α U W H L ∧
      S = (footprint W).map (Function.Embedding.subtype (fun x => x ∈ U))

def typeIndex (b : ℝ) (L : ℕ) : ℕ := max L ⌈1/b⌉₊

def margin (n : ℕ) (α : ℕ → ℝ) (b : ℝ) (L : ℕ) :=
  min (1/(2*n:ℝ)) (α (typeIndex b L))

theorem type_walk (s : WalkScale) (q : ℕ) :
    (q:ℝ)^(s.length-1)/(typeIndex s.b s.length : ℝ) ≤ s.b*q^(s.length-1) := by
  let j := typeIndex s.b s.length
  have large : 3 ≤ j := s.acceptable.2.2.2.2.1.trans (le_max_left _ _)
  have jp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have est : 1/s.b ≤ (j:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _))
  apply (div_le_iff₀ jp).mpr
  nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ s.acceptable.1).mp est)
    (show (0:ℝ) ≤ (q:ℝ)^(s.length-1) by positivity)]

theorem competitor_of_cell {D n N J r : ℕ} (np : 0 < n) {α : ℕ → ℝ}
    (U : Finset V) (size : U.card ≤ N*D) {hr : 0 < r} {cap : (G.cutTo U).MultiplicityLE r}
    {s : WalkScale} (index : typeIndex s.b s.length ≤ J) {τ : ℝ}
    (loss : (r:ℝ)*τ ≤ margin n α s.b s.length*D)
    (P : WideCorePartition (G.cutTo U) (Δ := D) hr cap s τ)
    (W : Finset (U × Bool)) (hw : W ∈ P.parts) :
    G.Competitor D n N J α ((footprint W).map (Function.Embedding.subtype (fun x => x ∈ U))) := by
  let H := WeightedWalks.heavyGraph (WeightedWalks.bundleWeights (G.cutTo U) hr cap) s.rho_pos
  refine ⟨U,W,H,s.length,_,size,index,?_,rfl⟩
  refine ⟨P.shape W hw, fun b => (P.size W hw b).2,
    ⟨s.acceptable.2.2.2.2.1, le_max_left _ _,s.acceptable.2.2.2.2.2⟩,?_,?_,?_,?_⟩
  · intro x y h
    change s.ρ ≤ ((G.cutTo U).multiplicity x y : ℝ) / r at h
    rw [G.cutTo_multiplicity] at h
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, zero_div] at h
    exact s.rho_pos.not_ge h
  · intro b u hu
    have d := P.degree W hw b u hu
    simp_rw [G.cutTo_multiplicity] at d
    have mm : margin n α s.b s.length ≤ min (1/(n:ℝ)) (α (typeIndex s.b s.length)) :=
      min_le_min (one_div_le_one_div_of_le (by positivity) (by linarith)) le_rfl
    apply le_trans _ d
    nlinarith only [loss,mul_le_mul_of_nonneg_right mm (Nat.cast_nonneg D (α := ℝ))]
  · intro fixed u v
    exact (type_walk s U.card).trans (by simpa only [Fintype.card_coe] using P.ordinary W hw fixed u v)
  · intro apart u v
    exact (type_walk s U.card).trans (by simpa only [Fintype.card_coe] using P.bipartite W hw apart u v)

end
end MultiTotal.Graph

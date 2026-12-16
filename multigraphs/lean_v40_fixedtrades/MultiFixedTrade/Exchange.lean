import MultiFixedTrade.Pools

/-! Simultaneous exchanges at any fixed multiplicity. The
centers are distinct by the strict majority condition. -/

namespace MultiTotal.FixedTrade

open Trade
open Finset Bits
open scoped Classical
noncomputable section

variable {V E C L I : Type} [Fintype L] [Fintype C]
    {G : Graph V E} {M N : G.Painting (C ⊕ L)} {O : Finset V}
    {A B : I → Finset V} {s : I → ℤ} {m : I → ℝ} {x : I → V}
    {p d μ : ℕ} {θ γ η g b : ℝ}

variable [Fintype E]

theorem exchanges (M : G.Painting (C ⊕ L))
    (O : Finset V) (A B : I → Finset V) (x : I → V) (s : I → ℤ) (m : I → ℝ)
    (sc : Attach.Scale p d θ γ η) (pal : p + Fintype.card C = d + 2)
    (bp : 0 ≤ b) (tiny : ((μ:ℝ)+1)*b ≤ θ*γ) (error : 2 + (d:ℝ)^((9:ℝ)/10)/γ ≤ b*d)
    (mp : ∀ i, 0 < m i) (gn : 0 ≤ g)
    (degree : ∀ y, G.deg y ≤ d) (mult : ∀ y z, (G.bundle y z).card ≤ μ)
    (apart : ∀ i, Disjoint (A i) (B i))
    (sep : Pairwise fun i j => Disjoint (A i ∪ B i) (A j ∪ B j))
    (exterior : ∀ i, Disjoint O (A i ∪ B i)) (center : ∀ i, x i ∈ O)
    (high : ∀ i, (d:ℝ)/2 < G.edgeTo (A i ∪ B i) (x i))
    (supply : ∀ i, Supply G M (A i) (B i) (x i) p d θ γ b)
    (old : ∀ i, bounds (discrepancy M A B s i) d (m i) g)
    (low : ∀ i, mass (discrepancy M A B s i) < θ*p) :
    ∃ N, Result M N O A B s m p d θ g := by
  have select (i : I) :
      ∃ (P Q : Finset (C ⊕ L)) (σ : (C ⊕ L) ≃ (C ⊕ L)), Swap G M (A i) (B i) (x i) P Q σ ∧
        P ⊆ late C L ∧ Q ⊆ late C L ∧ P.card = ⌊θ*p⌋₊ ∧ Q.card = ⌊θ*p⌋₊ ∧
        ∀ c ∈ P ∪ Q, discrepancy M A B s i c = 0 := by
    have out := disjoint_left.mp (exterior i) (center i)
    have xa : x i ∉ A i := fun a => out (mem_union_left _ a)
    have xb : x i ∉ B i := fun b => out (mem_union_right _ b)
    exact FixedTrade.select (supply i) sc (mult _) bp tiny error
      (discrepancy M A B s i) (low i) (apart i) xa xb
  choose P Q σ pair using select
  have h : Switch G M O A B x P Q σ :=
    ⟨apart,sep,exterior,center,centers_injective G _ _ degree sep high,fun i => (pair i).1⟩
  exact ⟨_,h.result sc pal mp gn old low (fun i => (pair i).2)⟩

end
end MultiTotal.FixedTrade

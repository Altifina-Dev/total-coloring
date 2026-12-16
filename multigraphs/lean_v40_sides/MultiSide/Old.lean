import MultiDivision.Combine
import MultiDivision.Totals
import MultiDivision.BipBounds

/-!
# Unreplaced parts after expansion

Summing the colorwise coverage identity over the late palette preserves
the degree total on each untouched part. On paired parts the same identity
preserves the signed difference separately for each color.
-/

namespace MultiTotal.Side

open Finset Graph Attach

variable {V E I L : Type} {G : Graph V E} {C F : I → Type}
    {loc : V → Option (Σ i, C i)} {sep : Separate G loc}
    {H : ∀ i, Graph (C i) (F i)} (M : (assemble G loc sep H).Painting L)

theorem old_offset (S T : Finset V) (offS : ∀ x ∈ S, loc x = none)
    (offT : ∀ x ∈ T, loc x = none) (s : ℤ) :
    (expand M).offset S T s =
      M.offset (S.map Function.Embedding.inl) (T.map Function.Embedding.inl) s := by
  funext l
  rw [Painting.offset,Painting.offset,expand_coverage M S offS,expand_coverage M T offT]

variable [Fintype E] [Fintype I] [∀ i, Fintype (F i)] [Fintype L]
    {D : PairedParts (V ⊕ Σ i, C i)} {S T : Finset V} {d : ℕ} {γ : ℝ}

include M in
theorem old_total (S : Finset V) (off : ∀ x ∈ S, loc x = none) :
    (∑ x ∈ S.map Function.Embedding.inl, (assemble G loc sep H).deg x) =
      ∑ x ∈ S, G.deg x := by
  rw [← M.coverage_total,← (expand M).coverage_total]
  exact sum_congr rfl fun l _ => (expand_coverage M S off l).symm

theorem old_coverage {r : ℕ} {β b : ℝ} (bal : D.Balanced M)
    (hs : S.map Function.Embedding.inl ∈ D.parts) (off : ∀ x ∈ S, loc x = none)
    (gp : 0 < γ) (bn : 0 ≤ β) (pal : Fintype.card L + r = d + 2)
    (low : γ*d ≤ Fintype.card L)
    (total : ((∑ x ∈ S, G.deg x : ℕ) : ℝ) + b = β * d^2)
    (early : |b - r*β*d| ≤ (d:ℝ)^((19:ℝ)/10)) (l : L) :
    ((expand M).coverage S l : ℝ) ≤ β*d + 2 + (d:ℝ)^((9:ℝ)/10) / γ := by
  rw [expand_coverage M S off]
  exact bal.unreplaced hs gp bn pal low (by rw [old_total M S off,total]) early l

theorem old_bip {K : Type} [Fintype K] {e : K → ℝ} {p bA bB : ℕ} {s : ℤ}
    {θ η m g κ δ : ℝ} (bal : D.Balanced M) (hs : S.map Function.Embedding.inl ∈ D.parts)
    (mate : D.mate (S.map Function.Embedding.inl) = T.map Function.Embedding.inl)
    (offS : ∀ x ∈ S, loc x = none) (offT : ∀ x ∈ T, loc x = none)
    (left : ∑ x ∈ S, G.deg x = bA) (right : ∑ x ∈ T, G.deg x = bB)
    (card : Fintype.card L = p) (sc : Attach.Scale p d θ γ η)
    (pal : p + Fintype.card K = d + 2) (cost : κ + 4*δ ≤ γ/10000)
    (mp : 0 < m) (gn : 0 ≤ g) (old : Walk.After e d η m κ δ g)
    (signed : |(Group.signedLate p bA bB s : ℝ)| ≤ (κ + 4*δ)*m + 23*η*d) :
    Bits.BipBounds e ((expand M).offset S T s) d m g := by
  rw [old_offset M S T offS offT,← mate]
  exact Bits.unreplaced_bip bal hs ((old_total M S offS).trans left)
    (by rw [mate,old_total M T offT,right]) card sc pal cost mp gn old signed

end MultiTotal.Side

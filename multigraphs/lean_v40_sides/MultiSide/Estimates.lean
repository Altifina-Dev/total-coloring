import MultiSide.Old
import MultiSide.Orient

/-! Estimates on the expanded painting. The bounds for unreplaced
parts can be used once the early counts are read out. -/

namespace MultiTotal.Side

open Finset Graph Attach TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype E] {G : Graph V E} {p : ℕ}

structure Estimates (P : Parts I V) (picked : I → Prop)
    (M : G.Painting (Fin p)) (θ b : ℝ) : Prop where
  selected : ∀ a, picked a →
    (∀ l, (M.coverage (P.part a) l:ℝ) ≤ b) ∧ (P.opposite a ≠ a →
      ∃ z τ, Bits.ReplacementBounds
        (M.offset (P.part a) (P.part (P.opposite a))
          ((P.part a).card - ((P.part (P.opposite a)).card:ℤ))) p z τ θ)
  counts : ∀ a, ¬picked a → ∀ {d r : ℕ} {β γ u : ℝ},
    0 < γ → 0 ≤ β → p + r = d + 2 → γ*d ≤ p →
    ((∑ x ∈ P.part a, G.deg x : ℕ):ℝ) + u = β*d^2 →
    |u - r*β*d| ≤ (d:ℝ)^((19:ℝ)/10) →
    ∀ l, (M.coverage (P.part a) l:ℝ) ≤ β*d + 2 + (d:ℝ)^((9:ℝ)/10)/γ
  bip : ∀ a, ¬picked a → ∀ {K : Type} [Fintype K] {e : K → ℝ}
    {d bA bB : ℕ} {s : ℤ} {γ η m g κ δ : ℝ},
    (∑ x ∈ P.part a, G.deg x) = bA →
    (∑ x ∈ P.part (P.opposite a), G.deg x) = bB →
    Attach.Scale p d θ γ η → p + Fintype.card K = d + 2 → κ + 4*δ ≤ γ/10000 →
    0 < m → 0 ≤ g → Walk.After e d η m κ δ g →
    |(Group.signedLate p bA bB s : ℝ)| ≤ (κ + 4*δ)*m + 23*η*d →
    Bits.BipBounds e (M.offset (P.part a) (P.part (P.opposite a)) s) d m g

variable [Fintype J] {C F : J → Type} [∀ j, Fintype (F j)] {θ b : ℝ}
    {loc : V → Option (Σ i, C i)} {sep : Separate G loc}
    {H : ∀ i, Graph (C i) (F i)} {D : PairedParts (V ⊕ Σ i, C i)}

theorem estimates (P : Parts I V) (nonempty : ∀ a, (P.part a).Nonempty)
    (picked : I → Prop) (opp : ∀ a, picked a → picked (P.opposite a))
    (i : J → I)
    (all : ∀ a, picked a → ∃ l, P.part (i l) ∪ P.part (P.opposite (i l)) =
      P.part a ∪ P.part (P.opposite a))
    (M : (assemble G loc sep H).Painting (Fin p)) (bal : D.Balanced M)
    (off : ∀ a, ¬picked a → ∀ x ∈ P.part a, loc x = none)
    (old : ∀ a, ¬picked a → (P.part a).map Function.Embedding.inl ∈ D.parts ∧
      D.mate ((P.part a).map Function.Embedding.inl) =
        (P.part (P.opposite a)).map Function.Embedding.inl)
    (h : Checks (expand M) (fun l => P.part (i l) ∪ P.part (P.opposite (i l)))
      (P.part ∘ i) (P.part ∘ P.opposite ∘ i) (fun l => P.opposite (i l) ≠ i l)
      (fun l => (P.part (i l)).card - ((P.part (P.opposite (i l))).card:ℤ)) p θ b) :
    Estimates P picked (expand M) θ b := by
  constructor
  · intro a ha
    obtain ⟨l,eq⟩ := all a ha
    exact orient P i (expand M) h nonempty a l eq
  · intro a ha d r β γ u gp bn pal low tot early
    exact old_coverage M (r := r) bal (old a ha).1 (off a ha) gp bn
      (by rw [Fintype.card_fin]; exact pal) (by rw [Fintype.card_fin]; exact low) tot early
  · intro a ha K inst e d bA bB s γ η m g κ δ left right sc pal cost mp gn before bound
    have other : ¬picked (P.opposite a) := fun hp => ha (P.inv a ▸ opp _ hp)
    exact old_bip M bal (old a ha).1 (old a ha).2 (off a ha) (off _ other)
      left right (Fintype.card_fin p) sc pal cost mp gn before bound

end
end MultiTotal.Side

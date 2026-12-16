import MultiFixedTrade.Adjusted
import MultiFixedTrade.Coverage
import MultiFixedTrade.Numeric
import MultiFixedTrade.Menu

/-! Estimates on the same kept-edge painting after all trades.
The previous painting remains available for the estimates on
individual types. -/

namespace MultiTotal.FixedTrade

open Finset Graph Stage TotalColoring.Host Placement
open scoped Classical
noncomputable section

variable {V E I J : Type} [Fintype E] {G : Graph V E} {P : Parts I V} {d r p : ℕ}
    [DecidableRel G.underlying.Adj] {C : Grouping P J} {Z : Finset V}
    {L : Finset (Finset V)} {U : Fin r → Finset E} {D : Finset E}
    {paint : V → Option (Fin r)} {small : I → Prop}
    {A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)}
    {M : (G.spanning D).Painting (Fin p)} {f : ↥Z → Fin r ⊕ Fin p}

structure Report (C : Grouping P J) (G : Graph V E) [DecidableRel G.underlying.Adj]
    (small : I → Prop) (Z : Finset V) (f : ↥Z → Fin r ⊕ Fin p)
    (d : ℕ) (t θ₂ b : ℝ)
    (A N : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)) : Prop where
  trades : Adjusted P Z small d θ₂ t A N
  free : ∀ x, ¬N.hit (f x) x.val
  general : ∀ i c, (N.coverage (P.part i) c:ℝ) ≤ Stage.density G P d i*d + 2*b*d
  ordinary : ∀ i, P.opposite i = i →
    let W := Ordinary.columns (P.part i).card (N.coverage (P.part i))
    W.card ≤ 2*(P.part i).card ∧
    (small i → Contacts.Visible G P t d i → θ₂*p/2 ≤ (W.card:ℝ))
  paired : ∀ i, P.opposite i ≠ i →
    let s := N.offset (P.part i) (P.part (P.opposite i)) (difference P i)
    Menu s (decide (i ∉ C.K)) d (Walk.width (P.part i) (P.part (P.opposite i))) ∧
    (small i → Contacts.Visible G P t d i → θ₂*p/2 ≤ Trade.mass s)

variable [Fintype I] [Fintype V] [DecidableEq V] {μ n₀ k n : ℕ} {θ₁ θ₂ b η κ δ z g q ν : ℝ}

local notation "pick" => Contacts.Pick G P (fixedScale μ) small d θ₁
local notation "s₀" => (fun i => A.offset (P.part i) (P.part (P.opposite i)) (difference P i))
local notation "m₀" => (fun i => Walk.width (P.part i) (P.part (P.opposite i)))

set_option maxHeartbeats 1500000 in
theorem report (num : Numeric n₀ μ n d r p k z θ₁ θ₂ g b η κ δ)
    (join : Bits.Joined G (G.keptEdges P) D U G.underlying d q ν Z L paint M A f)
    (late : Side.Estimates P pick M θ₂ (Side.limit d (20*z) η)) (spread : Spread P pick M)
    (cov : Coverage C G pick A d b (20*z) η)
    (reg : ∀ x, G.deg x = d) (mu : G.mu ≤ μ)
    (nonempty : ∀ i, (P.part i).Nonempty) (out : ∀ x, P.exterior x ↔ x ∈ Z)
    (den : ∀ i, i ∉ C.K ∨ P.opposite i ≠ i → Stage.density G P d i ≤ η)
    (lower : ∀ i, 8*fixedScale μ*d ≤ m₀ i)
    (old : ∀ i, P.opposite i ≠ i →
      OffsetBounds (Trade.early (s₀ i)) (decide (i ∉ C.K)) d (m₀ i) b (10^8) κ δ)
    (feed : ∀ i, small i → P.opposite i ≠ i → ∀ x, P.exterior x →
      (1-θ₁/2)*d ≤ G.edgeTo (P.part i ∪ P.part (P.opposite i)) x →
      Trade.Supply (G.spanning (G.keptEdges P)) A (P.part i) (P.part (P.opposite i)) x
        p d θ₂ (20*z) b)
    (ord : ∀ i, P.opposite i = i →
      (Ordinary.columns (P.part i).card (A.coverage (P.part i))).card ≤ 2*(P.part i).card)
    (vis : ∀ i, P.opposite i = i → small i → Contacts.Visible G P (fixedScale μ) d i →
      θ₂*p/2 ≤ ((Ordinary.columns (P.part i).card (A.coverage (P.part i))).card:ℝ)) :
    ∃ N, Report C G small Z f d (fixedScale μ) θ₂ b A N := by
  obtain ⟨wide,N,adj⟩ := adjusted (grouped := fun i => decide (i ∉ C.K)) join late spread
    num.localScale reg num.dp num.pal num.cost num.tiny num.mass (fun i h => den i (.inr h))
    old mu nonempty out num.pd num.short num.bp num.trade num.tail feed
  refine ⟨N,adj,fun x h => join.free x ((adj.exterior _ x.property _).mp h),
    cov.after num.localScale num.limit num.enough num.early num.tail den adj.penalty,?_,?_⟩
  · intro i fixed
    rw [funext (adj.ordinary i fixed)]
    exact ⟨ord i fixed,vis i fixed⟩
  · intro i pair
    have le := wide i pair
    exact ⟨adj.menu_of_sum num.localScale num.pal num.cost num.tiny num.small i pair (lower i)
      (old i pair) le.point le.sum,(adj.paired i pair).2⟩

end
end MultiTotal.FixedTrade

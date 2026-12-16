import MultiTotalNext.PadPrune
import MultiTotalNext.PadLayers
import MultiStages.FeeScale

/-!
## Working virtual edges in Lemma 7.6, Step 3

The minimum degree of the padding graph leaves at most a tenth of the
degree for nonvirtual names at a long vertex. Subtract all these names
from the working degree on a single layer. This accounts for a possible
vertical edge lost in restriction and works for every part of the host.
-/

namespace MultiTotal.Graph

open Finset Factor TotalColoring.Host TotalColoring.Reserve TotalColoring.Split
open scoped Classical
noncomputable section

variable {V E F I Q : Type} [Fintype E] (G : Graph V E)

private theorem working_right (K : Graph V F) (W : Finset (E ⊕ F)) (x : V)
    (virt : E ⊕ F → Prop) [DecidablePred virt] (right : ∀ e, virt (.inr e)) :
    ((G.overlay K).star W x).card ≤
      ((G.overlay K).star (W.filter virt) x).card + G.deg x := by
  let T := (G.overlay K).star (W.filter virt) x
  have sub : (G.overlay K).star W x ⊆ T ∪ (G.star univ x).map Function.Embedding.inl := by
    rintro (e | e) he
    · refine mem_union_right _ (mem_map.mpr ⟨e, ?_, rfl⟩)
      exact G.mem_star.mpr ⟨mem_univ _, ((G.overlay K).mem_star.mp he).2⟩
    · obtain ⟨hw, inc⟩ := (G.overlay K).mem_star.mp he
      exact mem_union_left _ ((G.overlay K).mem_star.mpr ⟨mem_filter.mpr ⟨hw, right e⟩, inc⟩)
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [card_map] at count
  exact count

variable [Fintype V] [Fintype I] (P : Parts I V) {d N n j k h : ℕ} (J : G.PadGraphs P N d)

theorem nonvirtual_tenth (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (J i))
    {i : I} {x : V} (hx : x ∈ P.part i) :
    ((G.nonvirtual P N d).deg (.inl x) : ℝ) ≤ (d : ℝ) / 10 := by
  let v : G.PadLong P N d i := .inl ⟨x, hx⟩
  have total := congrArg (Nat.cast : ℕ → ℝ) ((pads i).long v)
  rw [Nat.cast_add] at total
  change ((G.nonvirtual P N d).deg (G.padEmbed P N d i (.inl v)) : ℝ) ≤ _
  rw [G.nonvirtual_long P]
  linarith only [total, (pads i).minimum (.inl v)]

variable [DecidableEq Q] {lab : G.PadVertex P N d → (G.padHost P J).EdgeType → Q}
    {R W : Finset (G.padHost P J).EdgeType}

theorem working_virtual_lower (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (J i))
    (split : OnOriginal (G.padHost P J) R W lab d n j k h)
    {i : I} {x : V} (hx : x ∈ P.part i) :
    (9 / 10 - share j) * d - 2 * ((2^j : ℕ) : ℝ) - 1 ≤
      (((G.padHost P J).star (W.filter (G.pruneLayout pads).virtualEdge) (.inl x)).card : ℝ) := by
  have part : (h : ℝ) ≤ ((G.padHost P J).star W (.inl x)).card + (1 : ℝ) := by
    have le : h ≤ ((G.padHost P J).star W (.inl x)).card + 1 := by
      rcases split.regH (.inl x) with a | b <;> omega
    exact_mod_cast le
  have count : (((G.padHost P J).star W (.inl x)).card : ℝ) ≤
      (((G.padHost P J).star (W.filter (G.pruneLayout pads).virtualEdge) (.inl x)).card : ℝ) +
      (G.nonvirtual P N d).deg (.inl x) := by
    rw [← Nat.cast_add, Nat.cast_le]
    exact (G.nonvirtual P N d).working_right
      (simpleNames (TotalColoring.Host.join (G.padEmbed P N d) J)) W (.inl x)
      (G.pruneLayout pads).virtualEdge (fun _ => rfl)
  linarith only [part, count, G.nonvirtual_tenth P J pads hx, split.degrees.restLow]

theorem working_virtual {η z : ℝ} (pads : ∀ i, PadSpec N d (G.padDemand P N d i) (J i))
    (split : OnOriginal (G.padHost P J) R W lab d n j k h) (hj : 2 ≤ j)
    (trim : 2 * ((2^j : ℕ) : ℝ) + 1 ≤ (d : ℝ) / 10)
    (budget : (24 * η * d + 9 * err d) / z ≤ (d : ℝ) / 2) :
    ∀ i, ∀ x ∈ P.part i, (24 * η * d + 9 * err d) / z ≤
      (((G.padHost P J).star (W.filter (G.pruneLayout pads).virtualEdge) (.inl x)).card : ℝ) := by
  intro i x hx
  refine budget.trans (le_trans ?_ (G.working_virtual_lower P J pads split hx))
  linarith only [trim, mul_le_mul_of_nonneg_right (share_small hj).2 (Nat.cast_nonneg d),
    Nat.cast_nonneg (α := ℝ) d]

end
end MultiTotal.Graph

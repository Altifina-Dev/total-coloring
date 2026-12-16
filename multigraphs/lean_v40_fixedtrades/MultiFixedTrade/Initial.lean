import MultiFixedTrade.Wide
import MultiFixedTrade.Total
import MultiPlacement.Combine

/-! Initial absolute discrepancy and single-color bounds on
both kinds of bipartite core. -/

namespace MultiTotal.FixedTrade

open Finset Graph TotalColoring.Host Stage Trade Bits Walk Placement
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype E] {G : Graph V E} {P : Parts I V} {d r p : ℕ}
    {κ δ γ θ η b u q ν : ℝ} {a : Bool} {picked : I → Prop}
    {Z : Finset V} {L : Finset (Finset V)} {U : Fin r → Finset E} {D : Finset E}
    [DecidableRel G.underlying.Adj] {paint : V → Option (Fin r)}
    {A : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p)}
    {M : (G.spanning D).Painting (Fin p)} {f : ↥Z → Fin r ⊕ Fin p}

local notation "s" => (fun i => A.offset (P.part i) (P.part (P.opposite i)) (difference P i))
local notation "m" => (fun i => width (P.part i) (P.part (P.opposite i)))

set_option maxHeartbeats 650000 in
theorem initial (join : Joined G (G.keptEdges P) D U G.underlying d q ν Z L paint M A f)
    (late : Side.Estimates P picked M θ u) (spread : Spread P picked M)
    (sc : Attach.Scale p d θ γ η) (reg : ∀ x, G.deg x = d) (dp : 0 < d)
    (pal : r+p = d+2) (fee : κ+4*δ ≤ γ/10000) (tiny : b ≤ γ/10000) (pay : 4*η ≤ b)
    (den : ∀ i, P.opposite i ≠ i → density G P d i ≤ η)
    (i : I) (pair : P.opposite i ≠ i) (mp : 0 < m i)
    (old : OffsetBounds (Trade.early (s i)) a d (m i) b (10^8) κ δ) :
    Wide (finalPart (s i)) d (m i) b κ δ ∧ (picked i → θ*p/2 ≤ mass (s i)) := by
  have same : finalPart (s i) = M.offset (P.part i) (P.part (P.opposite i)) (difference P i) := by
    funext c
    change A.offset _ _ _ (Function.Embedding.inr c) = _
    rw [Painting.offset,Painting.offset,M.coverage_of_hit A Function.Embedding.inr join.fresh,
      M.coverage_of_hit A Function.Embedding.inr join.fresh]
  by_cases chosen : picked i
  · obtain ⟨z,τ,data⟩ := (late.selected i chosen).2 pair
    have facts : ReplacementBounds (finalPart (s i)) p z τ θ := by rw [same]; exact data
    have point (j : Fin p) : |(finalPart (s i) j:ℝ)| ≤ 3 := by exact_mod_cast facts.single j
    refine ⟨⟨fun j => (point j).trans (le_add_of_nonneg_right (by positivity)),
      facts.upper.trans (le_max_left _ _)⟩,fun _ => ?_⟩
    have nn : 0 ≤ ∑ c, |Trade.early (s i) c| := sum_nonneg fun c _ => abs_nonneg _
    unfold Trade.mass halfSum
    linarith only [nn,facts.lower]
  refine ⟨wide_of_range sc mp fee tiny ?_ ?_,fun h => (chosen h).elim⟩
  · rw [same]
    exact spread.paired i chosen (difference P i)
  · have eq := total reg pair A pal
    have sum := Contacts.signed_estimate eq old.balance
      (difference_bound reg pair dp den) pay
    exact sum

end
end MultiTotal.FixedTrade

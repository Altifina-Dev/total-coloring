import MultiInc.Action
import MultiInc.Feed
import MultiInc.Signed
import MultiSide.Together

/-! Apply all exchanges to the same painting and retain the labels. -/

namespace MultiTotal.Stage

open Holder Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor Bits Attach
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

variable {pieces : I → Prop}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable [DecidableRel G.underlying.Adj]

open TotalColoring.Oriented

variable {G P Q} {p m : ℕ} {ε κ ν scale σ δ β : ℝ} {O : Finset V} {W : Finset (Finset V)}

set_option maxHeartbeats 5800000 in
theorem Together.adjusted
    (input : Together G P Q pieces p j r h m θ η t ε L κ ν scale σ δ O W)
    (dp : 0 < d) (mu : G.mu ≤ 2) (out : ∀ x, P.exterior x ↔ x ∈ O)
    (nonempty : ∀ i, (P.part i).Nonempty)
    (geo : G.SmallBounds P pieces d θ η) (few : Few G P pieces d η)
    (large : Large p d N m j θ η t β) (pal : r+p = d+2)
    (short : 400*θ < 4*share j) (cost : κ + 4*δ ≤ (4*share j)/10000)
    (tiny : 6*η ≤ θ/100000*(4*share j))
    (error : 2 + (d:ℝ)^((9:ℝ)/10)/(4*share j) ≤ η*d) :
    ∃ (Z : Fin r → Finset (↥((H).inside (X)))) (paint : ↥(X) → Option (Fin r))
      (M : (G.spanning (translate G P Q (uncolored Z))).Painting (Fin p))
      (A' B' : (G.spanning (G.keptEdges P)).Painting (Fin r ⊕ Fin p))
      (f : ↥O → Fin r ⊕ Fin p),
      Joined G (G.keptEdges P) (translate G P Q (uncolored Z))
        (fun i => translate G P Q (Z i)) G.underlying d scale ν O W
        (paint ∘ original G P N d) M A' f ∧
      ContactEstimates G P A' (Pick G P pieces d θ) d (4*share j) η ∧
      Adjusted P O pieces d θ A' B' ∧
      ParityBounds G P pieces d θ B' ∧ (∀ x, ¬B'.hit (f x) x.val) := by
  obtain ⟨K,inst,A,B,S,R,R',F,k,track,c,U,T,Z,paths,paint,ok,done,changes,rem,M,A',f,
    joined,parity,h⟩ := input
  have b := large.budget k c.setting.scale.lower c.first.high
  have bounds := contact_bounds G P Q b.scale pal rem.contacts
    (ok.contact_bounds c.setting.bounds changes done.matchings) large.scale.paths h joined
  have small : θ < 1 := by linarith only [short,b.scale.gl]
  have low : η ≤ θ/100000*(4*share j) := by linarith only [tiny,b.scale.en]
  obtain ⟨B',after⟩ := adjust c.setting.reg mu dp nonempty out b.scale pal small low error
    (fun _ hi pair _ hx high => rem.supply track b dp geo few large.six large.tail tiny
      joined bounds hi pair hx high)
    (fun _ pair => pretrade c rem b.scale done.matchings done.separate pal large.tail cost
      joined h geo pair)
  exact ⟨Z,paint,M,A',B',f,joined,bounds,after,parity.transfer after.ordinary,
    fun x hh => joined.free x ((after.exterior _ x.property _).mp hh)⟩

end
end MultiTotal.Stage

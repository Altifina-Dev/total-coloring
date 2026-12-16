import MultiLate.Remaining

/-! All bounds on the remaining graph come from the same
named early coloring, with the original protected names and reserve. -/

namespace MultiTotal.Stage

open Holder Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

variable [DecidableRel G.underlying.Adj]

open TotalColoring.Oriented

def LateInput (p j r h m : ℕ) (θ η t ε L κ ν scale σ δ : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    Common G P Q A B S R R' F θ η (4*share j) t ε j k r ∧
    ∃ (U : Fin r → Finset (H).EdgeType)
      (T Z : Fin r → Finset (↥((H).inside (X)))) (paths : System.Trial (↥(X)) (Fin r) m → Prop)
      (paint : ↥(X) → Option (Fin r)),
      let U₁ := fun i => narrow (H) (X) (U i)
      Joint G P Q (X) A B S Y (G.liftNames P Q F) R' r h k (4*share j) η L U ∧
      Walk.Painted (H₀) (narrow (H) (X) R') (narrow (H) (X) (G.liftNames P Q F))
        U₁ T Z S A B k G.underlying O W (original G P N d) (testPart G P N d)
        d scale δ ((σ^2)^2) ν paths paint ∧
      Walk.SiteCounts (H₀) U₁ Z (testPart G P N d) m d ∧
      Remaining G P Q A B S R F Z paint p η κ δ

variable {G P Q} {m : ℕ} {ε z cap τ κ ν scale σ δ : ℝ}
    {O : Finset V} {W : Finset (Finset V)}

variable {p : ℕ}

set_option maxHeartbeats 6200000 in
theorem PaintedTransfers.late
    (q : PaintedTransfers G P Q j r h m θ η t ε L z cap τ κ ν scale σ δ O W)
    (host : ∀ v, (H).deg v = d)
    (sc : LateScale d N m (4*share j) η t)
    (pal : 3*(d:ℝ)/4 ≤ r) (split : p+r = d+2) (room : (p:ℝ) ≤ 2*(4*share j)*d) :
    LateInput G P Q p j r h m θ η t ε L κ ν scale σ δ O W := by
  obtain ⟨K',inst,A,B,S,R,R',F,k,c,ret,U,D,ok,inputs,spec,s,eq,transfers,out,paper,trials,tests⟩ := q
  obtain ⟨tab,x,T,law,pos,safe,swaps,sets,sites,dis,ind,prior,avg,
    M,paths,usedEq,ins,pack,counts,terminal,Z,paint,done,misses⟩ := out
  have changes := done.site_counts swaps sets sites (testPart_watched G P Q)
  refine ⟨K',inst,A,B,S,R,R',F,k,c,U,T,Z,paths,paint,ok,done,changes,?_⟩
  have cost := ok.reserves c sc changes done.matchings done.separate
  refine ⟨(ok.contact_bounds c.setting.bounds changes done.matchings).early sc c.setting.geom pal,
    swaps.after done.individual done.total (ok.before c.setting),done.protected_uncolored,?_,
    ?_,cost.1,cost.2⟩
  · intro v hv
    simpa only [Fintype.card_fin] using done.live_degree_sum v hv (c.setting.live_degree host v hv)
  · intro i hi x hx
    exact ok.pair_degree c c.paired_split host rfl changes done.matchings done.separate
      sc.pair split room hi hx

end
end MultiTotal.Stage

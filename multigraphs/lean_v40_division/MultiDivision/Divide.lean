import MultiDivision.Recover
import MultiDivision.Expand
import MultiSurvive.Complete

/-! Division on the physical late graph from the same early matchings
as in Theorem 5.5. The block family can be chosen after the
replacement data, and before the coloring. -/

namespace MultiTotal.Stage

open Holder Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor Bits
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] (G : Graph V E)
    (P : Parts I V) {d N r h j k p m : ℕ} (Q : G.PadGraphs P N d)
    [DecidableRel G.underlying.Adj]

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "f" => original G P N d

def Divisions (small : I → Prop) (Z : Fin r → Finset (H₀).EdgeType)
    (paint : ↥(X) → Option (Fin r)) (p : ℕ) (θ scale ν : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (U : J → Finset V),
    (∀ l, ∃ i, Pick G P small d θ i ∧ U l = P.part i ∪ P.part (P.opposite i)) ∧
    (∀ i, Pick G P small d θ i → ∃ l, U l = P.part i ∪ P.part (P.opposite i)) ∧
    Divided (G.spanning (translate G P Q (uncolored Z))) U p (θ/100000)
      G.underlying d scale ν O W (paint ∘ (f))

open TotalColoring.Oriented

def Split (pieces : I → Prop) (p j r h m : ℕ) (θ η t ε L κ ν scale σ δ β : ℝ)
    (O : Finset V) (W : Finset (Finset V)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (A B : K → Finset (↥(active G P N d)))
    (S : Finset (↥(active G P N d))) (R R' : Finset (H).EdgeType) (F : Finset E) (k : ℕ),
    let Y := assign S (coreMass (H₀) (narrow (H) (X) R) A B (k:ℝ)) ε
    Tracks G P Q pieces j θ R ∧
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
      Remaining G P Q A B S R F Z paint p η κ δ ∧
      Result G P Q pieces Z R p j k θ η β ∧
      Divisions G P Q pieces Z paint p θ scale ν O W

variable {G P Q} {pieces : I → Prop} {b n : ℕ} {θ η t ε L κ ν scale σ δ β : ℝ}
    {O : Finset V} {W : Finset (Finset V)}

set_option maxHeartbeats 3200000 in
theorem Completed.divide
    (input : Completed G P Q pieces p j r h m θ η t ε L κ ν scale σ δ β O W)
    (hd : 0 < d) (hc : First.Contacts G.underlying d σ O W)
    (out : ∀ x ∈ O, P.exterior x) (size : ∀ T ∈ W, T.card ≤ 2*d)
    (params : TotalColoring.Kempe.Scale p d b n (σ^2) ν scale) (pal : r+p = d+2) :
    Split G P Q pieces p j r h m θ η t ε L κ ν scale σ δ β O W := by
  obtain ⟨K,inst,A,B,S,R,R',F,k,track,c,U,T,Z,paths,paint,ok,done,changes,rem,res⟩ := input
  refine ⟨K,inst,A,B,S,R,R',F,k,track,c,U,T,Z,paths,paint,ok,done,changes,rem,res,?_⟩
  obtain ⟨J,inst',D,parts,all,_,_,given⟩ := res
  choose i hi using parts
  let V₁ (l : J) := P.part (i l) ∪ P.part (P.opposite (i l))
  have eq (l) : D l = (V₁ l).map (f) := (hi l).2
  have colored := recover G P Q D _ V₁ eq given
  refine ⟨J,inst',V₁,fun l => ⟨i l,(hi l).1,rfl⟩,?_,done.divide hd hc size params colored ?_ ?_⟩
  · intro a ha
    obtain ⟨l,hl⟩ := all a ha
    exact ⟨l,(map_injective (f)) ((eq l).symm.trans hl)⟩
  · intro x hx l
    exact fun mem => (not_or.mpr ⟨out x hx (i l),out x hx (P.opposite (i l))⟩)
      (mem_union.mp mem)
  · intro x hx free
    rw [G.spanning_deg,translate_exterior G P Q _ (out x hx)]
    have deg := rem.degree _ (done.live x hx)
    simp only [free,ite_true] at deg
    omega

end
end MultiTotal.Stage

import MultiSide.Cases
import MultiSide.Color
import MultiSurvive.Result

/-! The selected sets and representatives of the actual graph
of uncolored edges can be chosen together with the late painting. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {d N r j k p h m : ℕ} {Q : G.PadGraphs P N d}
    {β γ η t θ ε κ δ u L : ℝ} {F : Finset E} {R R' F₀ : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "M" => narrow (H) (X) R

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {e : ↥(active G P N d) → Option K} {T : Fin r → Finset (G.padHost P Q).EdgeType}
    {Z : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}
    {paint : ↥(active G P N d) → Option (Fin r)}

variable {small : I → Prop} {J : Type}

variable [DecidableRel G.underlying.Adj]

local notation "f" => original G P N d

def selectedCore (P : Parts I V) (b : I) := P.part b ∪ P.part (P.opposite b)

def difference (P : Parts I V) (b : I) : ℤ :=
  (P.part b).card - ((P.part (P.opposite b)).card:ℤ)

def Layout (G : Graph V E) [DecidableRel G.underlying.Adj] (P : Parts I V)
    (Q : G.PadGraphs P N d) (small : I → Prop)
    (Z : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d))))
    (p j : ℕ) (θ η : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (i : J → I),
    (∀ l, Pick G P small d θ (i l)) ∧
    (∀ a, Pick G P small d θ a → ∃ l, selectedCore P (i l) = selectedCore P a) ∧
    Side.Colored (G.spanning (translate G P Q (uncolored Z))) (selectedCore P ∘ i)
      (P.part ∘ i) (P.part ∘ P.opposite ∘ i) (fun l => P.opposite (i l) ≠ i l)
      (difference P ∘ i) p (θ/100000) (Side.limit d (4*share j) η)

set_option maxHeartbeats 4800000 in
theorem Result.layout (res : Result G P Q small Z R p j k θ η β)
    (geo : G.SmallBounds P small d θ η) (track : Tracks G P Q small j θ R)
    (budget : Budget p d N k θ (4*share j) η β)
    (c : Common G P Q A B S R R' F θ η (4*share j) t ε j k r)
    (rem : Remaining G P Q A B S R F Z paint p η κ δ)
    (thin : ∀ a, (H₀).Matching (Z a)) (sep : Pairwise fun a b => Disjoint (Z a) (Z b))
    (psum : p+r = d+2) (tiny : 400*θ < 4*share j) (large : 6 ≤ (d:ℝ)^((7:ℝ)/8))
    (tail : 2*(d:ℝ)^((9:ℝ)/10) ≤ η*d) (cost : κ + 4*δ ≤ (4*share j)/10000) :
    Layout G P Q small Z p j θ η := by
  obtain ⟨J,inst,W,parts,all,_,input,_⟩ := res
  let D := discard G P Q W (uncolored Z)
  have one (l : J) : ∃ b, Pick G P small d θ b ∧ W l = (selectedCore P b).map (f) ∧
      Side.LocalPlan ((H₀).spanning D) (W l)
        ((P.part b).map (f)) ((P.part (P.opposite b)).map (f))
        (P.opposite b ≠ b) (difference P b)
        p (θ/100000) (Side.limit d (4*share j) η) := by
    obtain ⟨i,hi,eq⟩ := parts l
    apply choose_sides W geo budget.scale tiny c rem thin sep psum tail cost hi eq
    intro ne
    have vis := (hi.2.resolve_left (fun h => ne h.1)).2.1
    have cut := visible_cut W geo track budget rem large hi.1 vis eq
    exact le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) p]) cut
  choose i ok using one
  let sets := selectedCore P ∘ i
  have eq (l : J) : W l = (sets l).map (f) := (ok l).2.1
  obtain ⟨pr,full⟩ := project G P Q W (uncolored Z) sets eq
  refine ⟨J,inst,i,fun l => (ok l).1,?_,Side.projected pr full ?_ ?_ ?_⟩
  · intro a ha
    obtain ⟨l,hl⟩ := all a ha
    exact ⟨l,(map_injective (f)) ((eq l).symm.trans hl)⟩
  · rw [← (show W = fun l => (sets l).map (f) from funext eq)]
    exact input.before
  · exact fun _ _ => rfl
  · intro l
    have plan := (ok l).2.2
    rw [eq l] at plan
    exact plan

end
end MultiTotal.Stage

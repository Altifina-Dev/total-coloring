import MultiSurvive.Supply
import MultiSurvive.Tests

/-!
Lemma 11.1 on the actual graph remaining after the early colors.
The input to the attachment theorem is retained for use with any
concrete choice of representatives and spoke assignments.
-/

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

variable (G P Q)

def Result (small : I → Prop) (Z : Fin r → Finset (H₀).EdgeType) (R : Finset (H).EdgeType)
    (p j k : ℕ) (θ η β : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (W : J → Finset (↥(X))),
    let D := discard G P Q W (uncolored Z)
    (∀ l, ∃ i, Pick G P small d θ i ∧
      W l = (P.part i ∪ P.part (P.opposite i)).map (original G P N d)) ∧
    (∀ i, Pick G P small d θ i →
      ∃ l, W l = (P.part i ∪ P.part (P.opposite i)).map (original G P N d)) ∧
    translate G P Q D = translate G P Q (uncolored Z) ∧
    Attach.Input (H₀) D (narrow (H) (X) R ∩ D) W p d (θ/100000) (4*share j) η β k (price d) ∧
    Attach.Colored ((H₀).spanning D) W p (θ/100000)

variable {G P Q}

variable (data : Joint G P Q (active G P N d) A B S e F₀ R' r h u (4*share j) η L T)
    (c : Common G P Q A B S R R' F θ η (4*share j) t ε j k r)
    (rem : Remaining G P Q A B S R F Z paint p η κ δ)
    (host : ∀ v, (G.padHost P Q).deg v = d) (scale : LateScale d N m (4*share j) η t)
    (changes : SiteCounts (induced (G.padHost P Q) (active G P N d))
      (fun a => narrow (G.padHost P Q) (active G P N d) (T a)) Z (testPart G P N d) m d)
    (thin : ∀ a, (induced (G.padHost P Q) (active G P N d)).Matching (Z a))
    (sep : Pairwise fun a b => Disjoint (Z a) (Z b))
    (psum : p+r = d+2)

include data c rem host scale changes thin sep psum

set_option maxHeartbeats 2600000 in
theorem Joint.lemma_11_1 (track : Tracks G P Q small j θ R)
    (geo : G.SmallBounds P small d θ η) (gap : (H).HostGap d N β)
    (budget : Budget p d N k θ (4*share j) η β)
    (tiny : 400*θ < 4*share j) (large : 6 ≤ (d:ℝ)^((7:ℝ)/8))
    (tail : 2*(d:ℝ)^((9:ℝ)/10) ≤ η*d) (cost : κ + 4*δ ≤ (4*share j)/10000) :
    Result G P Q small Z R p j k θ η β := by
  obtain ⟨J,inst,W,apart,parts,all⟩ := picks G P N d small θ
  have loc : ∀ l, Located G P N d small θ (W l) := by
    intro l
    obtain ⟨i,hi,eq⟩ := parts l
    exact ⟨i,hi.1,eq,fun _ hx => hi.outside geo budget.pos.le hx⟩
  have ok : ∀ l, Attach.Branch (H₀) (discard G P Q W (uncolored Z)) (W l) p d η := by
    intro l
    obtain ⟨i,hi,eq⟩ := parts l
    exact tests W geo track budget rem large c thin sep psum tiny tail cost hi eq
  have input := data.replacement_input c rem host scale changes thin sep psum track gap budget
    W apart loc ok
  exact ⟨J,inst,W,parts,all,translate_discard G P Q W (uncolored Z),input,input.assemble⟩

end
end MultiTotal.Stage

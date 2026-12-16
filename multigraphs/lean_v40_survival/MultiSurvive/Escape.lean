import MultiSurvive.Discard
import MultiSurvive.Compensate
import MultiSurvive.Budget
import MultiSurvive.Free
import MultiSurvive.Exterior
import MultiAttach.Input

/-!
The half gap, the slack and the number of uncolored edges avoiding
a replacement are all derived from the same early coloring. We still
parameterize the proof by the selected parts and their local tests.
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

local notation "f" => original G P N d

def Located (G : Graph V E) (P : Parts I V) (N d : ℕ) (small : I → Prop) (θ : ℝ)
    (W : Finset (↥(active G P N d))) : Prop :=
  ∃ i, small i ∧ W = (P.part i ∪ P.part (P.opposite i)).map (original G P N d) ∧
    ∀ x, P.exterior x → G.edgeTo (P.part i ∪ P.part (P.opposite i)) x ≤ (1-θ/2)*d

set_option maxHeartbeats 450000 in
theorem Remaining.degree_lt (rem : Remaining G P Q A B S R F Z paint p η κ δ)
    (c : Common G P Q A B S R R' F θ η γ t ε j k r)
    (ps : 1 ≤ p) (psum : p+r = d+2) (v : ↥(X)) :
    ((H₀).star (uncolored Z) v).card + 1 ≤ p := by
  rcases c.live_or_pair v with live | ⟨i,hi,x,hx,rfl⟩
  · have eq := rem.degree v live
    split at eq <;> omega
  · have pos : 0 < (p:ℝ) := Nat.cast_pos.mpr ps
    exact Nat.succ_le_of_lt ((Nat.cast_lt (α := ℝ)).mp
      ((rem.paired i hi x hx).trans_lt (by linarith only [pos])))

set_option maxHeartbeats 600000 in
theorem Remaining.escape (rem : Remaining G P Q A B S R F Z paint p η κ δ)
    (c : Common G P Q A B S R R' F θ η (4*share j) t ε j k r)
    (track : Tracks G P Q small j θ R) (budget : Budget p d N k θ (4*share j) η β)
    (psum : p+r = d+2) (W : J → Finset (↥(X))) (i : J)
    (whereAt : Located G P N d small θ (W i)) (v : ↥(X))
    (credit : (k:ℝ) - price d ≤ (p:ℝ) - ((H₀).star (discard G P Q W (uncolored Z)) v).card +
      ((H₀).star ((M) ∩ discard G P Q W (uncolored Z)) v).card) :
    4*(θ/100000)*p ≤ (p:ℝ) - ((H₀).star (discard G P Q W (uncolored Z)) v).card ∨
      12*(θ/100000)*p ≤ ((Odd.away (H₀) (W i) v ∩ discard G P Q W (uncolored Z)).card:ℝ) := by
  by_cases out : ∃ x, v = (f) x ∧ P.exterior x
  · obtain ⟨x,rfl,hx⟩ := out
    obtain ⟨b,hb,eq,few⟩ := whereAt
    obtain ⟨lab,ref,cl⟩ := track.1
    have away := rem.outside (i := b) (θ₁ := θ) (γ := 4*share j) (j := j) (lab := lab) (small := small)
      ref cl c.first hx hb rfl budget.small (few x hx)
      budget.pos.le budget.size budget.outer
    rw [eq]
    exact free_outside (H₀) (R := surviving G P Q R Z) (v := (f) x) (p := p) (a := θ/100000)
      (s := θ) (discard_sub G P Q W (uncolored Z)) inter_subset_right
      (Nat.le_of_succ_le (rem.degree_lt c budget.scale.positive psum _)) away
      (by linarith only [budget.pos])
  refine free_inside (H₀) (R := M) (W := W i) (v := v) (a := θ/100000) credit ?_ budget.room
  exact few_toward G P Q (R := R) (small := small) c.setting.reg c.setting.bounds track c.first.low W (uncolored Z)
    i v (fun x eq hx => out ⟨x,eq,hx⟩)

end
end MultiTotal.Stage

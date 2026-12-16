import MultiStep.Away
import MultiStep.Zones
import MultiStep.Stable

/-! No incidence at a live vertex is lost when discarding the paired
padding. Every loss there is paid for by the reserve exchanges. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

theorem live_card (R : Finset (H).EdgeType) (x : ↥(X)) (hx : x.val ∈ live G P N d) :
    ((H₀).star (narrow (H) (X) R) x).card = ((H).star R x.val).card := by
  rw [narrow_star_set]
  exact narrow_card (H) (X) (live_star_subset G P Q R (fun _ => (mem_active G P).mpr) hx)

private theorem loss_eq {Z W : Type} [DecidableEq W] (J : Graph Z W) (x : Z)
    {A B : Finset W} (sub : B ⊆ A) :
    (J.star B x).card + (J.star (A \ B) x).card = (J.star A x).card := by
  have eq : J.star A x = J.star B x ∪ J.star (A \ B) x := by
    ext e
    simp only [Graph.mem_star, mem_union, mem_sdiff]
    grind
  have dis : Disjoint (J.star B x) (J.star (A \ B) x) :=
    disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp (J.mem_star.mp h').1).2 (J.mem_star.mp h).1
  rw [eq, card_union_of_disjoint dis]

theorem live_bounds (first : FirstProperty G P Q F R R' j k (t * γ))
    (x : ↥(X)) (hx : x.val ∈ live G P N d) :
    k - (1 + 64 * (Real.log d)^2 / (t * γ)) ≤
      (((H₀).star (narrow (H) (X) R') x).card : ℝ) ∧
    (((H₀).star (narrow (H) (X) R') x).card : ℝ) ≤ k := by
  rw [live_card G P Q R' x hx]
  have eq := congrArg (Nat.cast : ℕ → ℝ) (loss_eq (H) x.val first.sub)
  rw [Nat.cast_add] at eq
  have cost := first.cost x.val
  rw [← mul_div_assoc] at cost
  rcases first.initial x.val with a | a
  · have e := congrArg (Nat.cast : ℕ → ℝ) a
    constructor <;> linarith only [e, eq, cost,
      Nat.cast_nonneg (α := ℝ) (((H).star (R \ R') x.val).card)]
  · have e := congrArg (Nat.cast : ℕ → ℝ) a
    rw [Nat.cast_add, Nat.cast_one] at e
    constructor <;> linarith only [e, eq, cost,
      Nat.cast_nonneg (α := ℝ) (((H).star (R \ R') x.val).card)]

end
end MultiTotal.Stage

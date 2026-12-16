import MultiSurvive.ExteriorNames
import MultiLate.Remaining

/-!
For any subfamily of the initial reserve star at an exterior vertex,
the active graph retains all its names. Only the early matchings can
remove names from this family.
-/

namespace MultiTotal.Stage

open Finset Graph Walk TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I]
    (G : Graph V E) (P : Parts I V) {d N r : ℕ} (Q : G.PadGraphs P N d)

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "f" => original G P N d

def surviving (R : Finset (H).EdgeType) (Z : Fin r → Finset (H₀).EdgeType) :=
  narrow (H) (X) R ∩ uncolored Z

variable {G P Q} {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {R : Finset (G.padHost P Q).EdgeType} {F : Finset E}
    {Z : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}
    {paint : ↥(active G P N d) → Option (Fin r)} {p : ℕ} {η κ δ : ℝ}
    (rem : Remaining G P Q A B S R F Z paint p η κ δ)

include rem

theorem Remaining.exterior_loss {x : V} (hx : P.exterior x)
    {D : Finset (H).EdgeType} (sub : D ⊆ (H).star R (.inl x))
    {T : Finset (H₀).EdgeType}
    (keep : ∀ e : (H₀).EdgeType, (H₀).Inc ((f) x) e → e.val ∈ D →
      e ∈ surviving G P Q R Z → e ∈ T) :
    (D.card : ℝ) - 3*(d:ℝ)^((7:ℝ)/8) ≤ T.card := by
  have vis : ((f) x).val ∈ live G P N d := by
    refine (mem_live G P).mpr ?_
    intro i hi
    exact (hx i ((Protect.block_iff G P N d x i).mp ((Protect.block_pad G P _ _).mp hi))).elim
  have star : (H).star D ((f) x).val = D := by
    ext e
    rw [Graph.mem_star]
    exact ⟨And.left,fun h => ⟨h,((H).mem_star.mp (sub h)).2⟩⟩
  have dr : D ⊆ R := fun _ h => ((H).mem_star.mp (sub h)).1
  have loss := rem.survive ((f) x) _ (narrow_mono (H) (X) dr)
  rw [live_card G P Q D _ vis,star] at loss
  refine loss.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro e he
  obtain ⟨both,inc⟩ := (H₀).mem_star.mp he
  obtain ⟨free,n⟩ := mem_inter.mp both
  exact keep e inc ((mem_narrow _ _).mp n)
    (mem_inter.mpr ⟨narrow_mono (H) (X) dr n,free⟩)

theorem Remaining.shore_loss (small : I → Prop) {x : V} (hx : P.exterior x) (i : I) :
    ((R ∩ (G.hostClasses P Q small).shore (.inl x) i).card : ℝ) - 3*(d:ℝ)^((7:ℝ)/8) ≤
      ((H₀).star (surviving G P Q R Z ∩ (H₀).boundary ((P.part i).map (f))) ((f) x)).card := by
  refine rem.exterior_loss hx ?_ ?_
  · intro e he
    obtain ⟨hr,shore⟩ := mem_inter.mp he
    exact (H).mem_star.mpr ⟨hr,((G.hostClasses P Q small).mem_shore.mp shore).1⟩
  · intro e inc he kept
    exact (H₀).mem_star.mpr ⟨mem_inter.mpr ⟨kept,
      (exterior_shore G P Q small hx i inc).mp (mem_inter.mp he).2⟩,inc⟩

theorem Remaining.outside_loss (small : I → Prop) {x : V} (hx : P.exterior x) (i : I) :
    (((H).star R (.inl x) \ (G.hostClasses P Q small).core (.inl x) i).card : ℝ) -
      3*(d:ℝ)^((7:ℝ)/8) ≤
    (Odd.away (H₀) ((P.part i ∪ P.part (P.opposite i)).map (f)) ((f) x) ∩
      surviving G P Q R Z).card := by
  refine rem.exterior_loss hx sdiff_subset ?_
  intro e inc he kept
  exact mem_inter.mpr ⟨(exterior_core G P Q small hx i inc).mp (mem_sdiff.mp he).2,kept⟩

end
end MultiTotal.Stage

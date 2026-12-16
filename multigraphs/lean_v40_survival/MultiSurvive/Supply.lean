import MultiSurvive.Escape

/-! The numerical and geometric estimates before identification. -/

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

set_option maxHeartbeats 900000 in
theorem Joint.replacement_input [Fintype J] (track : Tracks G P Q small j θ R)
    (gap : (H).HostGap d N β) (budget : Budget p d N k θ (4*share j) η β)
    (W : J → Finset (↥(X))) (apart : Pairwise fun i l => Disjoint (W i) (W l))
    (cores : ∀ i, Located G P N d small θ (W i))
    (parts : ∀ i, Attach.Branch (H₀) (discard G P Q W (uncolored Z)) (W i) p d η) :
    Attach.Input (H₀) (discard G P Q W (uncolored Z))
      ((M) ∩ discard G P Q W (uncolored Z)) W p d (θ/100000) (4*share j) η β k (price d) := by
  have sub := discard_sub G P Q W (uncolored Z)
  have credit := data.compensate_sub c rem host scale changes thin sep psum sub
  refine ⟨budget.scale,apart,(induced_mu (H) (X)).trans c.setting.hm,?_,
    inter_subset_right,fun v _ => credit v,?_,budget.power,?_,budget.spare,?_,parts⟩
  · intro v _
    have h : (H₀).star (discard G P Q W (uncolored Z)) v ⊆ (H₀).star (uncolored Z) v :=
      filter_subset_filter _ sub
    exact (Nat.add_le_add (card_le_card h) (le_refl 1)).trans
      (rem.degree_lt c budget.scale.positive psum v)
  · intro U _ few
    have bound := reserve_gap G P Q (D := (M) ∩ discard G P Q W (uncolored Z))
      c.first gap budget.bp.le budget.gap budget.order inter_subset_left U few
    refine le_trans (le_of_eq ?_) bound
    refine congrArg (fun T : Finset (H₀).EdgeType => 2 * (T.card:ℝ)) ?_
    ext e
    simp only [mem_inter]
  · exact mul_nonneg (by linarith only [budget.bs]) (Nat.cast_nonneg _)
  · intro i _ v _
    have h := rem.escape c track budget psum W i (cores i) v (credit v)
    rcases h with ha | hb
    · exact Or.inl ha
    refine Or.inr (hb.trans_eq (congrArg (fun T : Finset (H₀).EdgeType => (T.card:ℝ)) ?_))
    ext e
    simp only [mem_inter]

end
end MultiTotal.Stage

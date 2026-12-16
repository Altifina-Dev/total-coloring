import MultiCopies.Other
import MultiCopies.Wall
import MultiCopies.Induced
import MultiCopies.PlanParts

/-! Scale comparisons before inserting any new names.
For a cut meeting several copies the additive error is charged
once to each nonempty slice and hence at most once per cell. -/

namespace MultiTotal.Layers

open Finset Division Division.Frame Distribution Distribution.Layer
open scoped Classical
noncomputable section

variable {V E K F J C U B : Type} {G : Graph V E} {p : ℕ} [Fintype K]
    {P : Plan G J p} (T : Frame P C) (H : Graph (K × V) F) (real : F → Prop)
    (lab : (K × V) → F → Fin p → Bool) (virt : Finset F)
    [Fintype V] [DecidableEq V] [DecidableEq K] [DecidableEq E] [DecidableEq F]

local notation "D" => (frame T H real lab virt)
local notation "Q" => (plan P H real lab)


theorem frame_track {A : Finset E} {d j : ℕ} {b e : ℝ} (en : 0 ≤ e)
    (h : T.Track A d j b e) : (D).Track (copies K F A) d j (b+e) e := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,frame_cuts T H real lab virt en h.cuts,
    frame_induced T H real lab virt h.induced⟩
  · rintro ⟨k,x⟩ hx
    simp only [plan_X,plan_W] at hx
    rw [star_copies,card_map]
    exact h.regular x hx
  · rintro ⟨k,x⟩ hx i
    simp only [plan_X,plan_W] at hx
    change |((Q).cl (copies K F A) (k,x) i:ℝ)/d -
      ((Q).cl (copies K F T.A) (k,x) i:ℝ)/T.D| ≤ e
    rw [plan_cl,plan_cl]
    exact h.classes x hx i
  · rintro ⟨k,x⟩ hx
    simp only [plan_W] at hx
    change |(((Q).bag (copies K F A) (k,x)).card:ℝ)/d -
      (((Q).bag (copies K F T.A) (k,x)).card:ℝ)/T.D| ≤ e
    rw [plan_bag,plan_bag]
    exact h.bags x hx
  · rintro ⟨k,x⟩
    change |(((graph G H).star (copies K F A) (k,x)).card:ℝ)/d -
      (((graph G H).star (copies K F T.A) (k,x)).card:ℝ)/T.D| ≤ e
    simp only [star_copies,card_map]
    exact h.degree x
  · rintro ⟨k,x⟩ hx
    simp only [plan_X,plan_W] at hx
    change |((Q).count (copies K F A) (.reps (k,x)):ℝ)/d -
      ((Q).count (copies K F T.A) (.reps (k,x)):ℝ)/T.D| ≤ e
    rw [plan_reps,plan_reps]
    exact h.reps x hx
  · rintro ⟨k,x⟩ hx ⟨l,i⟩
    simp only [plan_X,plan_W] at hx
    change |((Q).count (copies K F A) (.group (k,x) (l,i)):ℝ)/d -
      ((Q).count (copies K F T.A) (.group (k,x) (l,i)):ℝ)/T.D| ≤ e
    by_cases ne : k = l
    · subst l
      rw [plan_group,plan_group]
      exact h.group x hx i
    · simp only [group_other P H real lab _ ne,Nat.cast_zero,zero_div,sub_self,abs_zero]
      exact en
  · rintro ⟨k,x⟩ hx ⟨l,i⟩
    simp only [plan_X,plan_W] at hx
    change |((Q).count (copies K F A) (.into (k,x) (l,i)):ℝ)/d -
      ((Q).count (copies K F T.A) (.into (k,x) (l,i)):ℝ)/T.D| ≤ e
    by_cases ne : k = l
    · subst l
      rw [plan_into,plan_into]
      exact h.into x hx i
    · simp only [into_other P H real lab _ ne,Nat.cast_zero,zero_div,sub_self,abs_zero]
      exact en
  · rintro ⟨k,i⟩ hi
    rw [plan_part,map_nonempty] at hi
    change |(Q).signed (copies K F A) (k,i)/d -
      (Q).signed (copies K F T.A) (k,i)/T.D| ≤ b+e+e
    rw [plan_signed,plan_signed]
    exact (h.signs i hi).trans (le_add_of_nonneg_right en)

end
end MultiTotal.Layers

import MultiCopies.Relation
import MultiCopies.Light
import MultiCopies.Padding
import MultiCopies.Legal
import MultiCopies.Counts

/-! All the original comparisons in Proposition 14.3 survive
copying. The extra virtual names have both endpoints in padding.
The initial comparisons ignore all extra names. -/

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


variable {A : Graph U B} [Fintype U] [Fintype B] [DecidableRel A.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ r a η θ : ℝ} {Y : A.Extraction T.D n N m α r a β γ}
    {L : Y.later.Tests} [Fintype E] [Fintype J]

variable [Fintype F]

omit [Fintype J] in
theorem frame_layout (h : T.Layout Y L η θ) (mp : 0 < T.μ)
    (extra : ∀ f ∈ virt, (H.a f).2 ∈ T.pad ∧ (H.b f).2 ∈ T.pad) :
    (D).Layout Y L η θ := by
  refine ⟨frame_trace T H real lab virt h mp,fun i => h.up i.2,fun i => h.size i.2,?_,
    frame_total T H real lab virt h.total,frame_light T H real lab virt h.light,?_,
    legal T H real lab virt h.legal,?_,?_,frame_pad T H real lab virt h.pad,
    frame_ends T H real lab virt h.ends extra,?_,frame_inside T H real lab virt h.inside,
    frame_other T H real lab virt h.other,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨k,i⟩
    rw [frame_B' T H real lab virt T.A,card_map]
    exact h.parity i
  · rintro ⟨k,x⟩ hx
    simp only [mem_union,plan_X,plan_W] at hx
    change ((graph G H).star (copies K F T.A) (k,x)).card = T.D
    rw [star_copies,card_map]
    exact h.regular x (mem_union.mpr hx)
  · rintro ⟨k,x⟩ hx
    change (0.75:ℝ) ≤ ((Q).count (copies K F T.A) (.reps (k,x)):ℝ)/T.D
    rw [plan_reps]
    exact h.heavy x ((plan_W _ _ _ _ _ _).mp hx)
  · rintro ⟨k,i⟩ ⟨l,x⟩ hx
    rw [plan_assigned,mem_map_put] at hx
    obtain ⟨rfl,hx⟩ := hx
    change 3*(T.D:ℝ) ≤ 16*(T.μ:ℝ)*(Q).count (copies K F T.A) (.group (l,x) (l,i))
    rw [plan_group]
    exact h.home i x hx
  · rintro ⟨k,x⟩ hx
    change 3/(32*(T.μ:ℝ)) ≤ (((Q).bag (copies K F T.A) (k,x)).card:ℝ)/T.D
    rw [plan_bag]
    exact h.saved x ((plan_W _ _ _ _ _ _).mp hx)
  · rintro (⟨k,e⟩ | f) he
    · exact h.real e ((inl_mem_copies F _ _ _).mp he)
    · exact (inr_notMem_copies K T.A f he).elim
  · rintro ⟨k,i⟩ ⟨l,x⟩ hx ⟨m,y⟩ hy
    rw [frame_B' T H real lab virt T.A,mem_map_put] at hx hy
    obtain ⟨rfl,hx⟩ := hx
    obtain ⟨rfl,hy⟩ := hy
    exact congrArg (fun c => (m,c)) (h.same i x hx y hy)
  · rintro ⟨k,i⟩
    rw [plan_part,card_map]
    exact h.left i
  · rintro ⟨k,i⟩
    rw [plan_part,map_nonempty,card_map]
    exact h.right i
  · rintro ⟨k,i⟩
    simp only [plan_part,map_nonempty,card_map]
    exact h.ratio i
  · rintro ⟨k,x⟩ hx hw
    simp only [plan_X] at hx
    simp only [plan_W] at hw
    change (((graph G H).star (copies K F T.A) (k,x)).card:ℝ) ≤ 8*θ*T.D
    rw [star_copies,card_map]
    exact h.rep x hx hw
  · rintro ⟨k,i⟩
    simp only [plan_part,map_nonempty,card_map]
    intro hi
    rw [h.diff i hi]
    exact congrArg (fun y : ℝ => y/T.D) (plan_signed P H real lab T.A k i).symm

end
end MultiTotal.Layers

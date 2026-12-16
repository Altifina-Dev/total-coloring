import MultiSwitch.SlotFrame
import MultiSwitch.Virtual

/-! Reserve the names of all available pairs as real, virtual
edges. Every subset of the enlarged working set respects the
original artificial and virtual labels. -/

namespace MultiTotal.Switch

open Finset Division Layers
open scoped Classical
noncomputable section

variable {V E F J C U B : Type} {G : Graph V E} {p : ℕ}
    {P : Plan G J p} (T : Frame P C) (H : Graph (Unit × V) F)
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

variable {O : Graph U B} [Fintype U] [Fintype B] [DecidableRel O.underlying.Adj]
    {n N m : ℕ} {α : ℕ → ℝ} {β γ ρ a η θ : ℝ} {Y : O.Extraction T.D n N m α ρ a β γ}
    {L : Y.later.Tests} {A : Finset E}

set_option maxHeartbeats 600000 in
theorem allocate (h : T.Layout Y L η θ) (mp : 0 < T.μ) (ok : T.Legal A)
    (ends : ∀ f, (H.a f).2 ∈ T.pad ∧ (H.b f).2 ∈ T.pad ∧ T.tag (H.a f).2 = T.tag (H.b f).2)
    (mult : ∀ x : Unit × V, x.2 ∈ P.X ∪ P.W → ∀ y : Unit × V, y.2 ∈ P.X ∪ P.W →
      ((graph G H).bundle x y).card ≤ T.μ) :
    ∃ idx : V → Option (Fin p), (slotFrame T H idx).Layout Y L η θ ∧
      (slotFrame T H idx).Legal (copies Unit F A ∪ vertical E univ) := by
  obtain ⟨idx,virt⟩ := virtual_index T ok
  let R := slotFrame T H idx
  let Q := plan P H (fun _ => True) (artLab idx)
  have old : R.Legal (copies Unit F A) := legal_copies T H _ _ _ ok
  have lay : R.Layout Y L η θ := frame_layout T H _ _ _ h mp
    (fun f _ => ⟨(ends f).1,(ends f).2.1⟩)
  have point (x : Unit × V) (hx : x ∈ Q.X ∪ Q.W) : x.2 ∈ P.X ∪ P.W := by
    rcases x with ⟨k,x⟩
    simpa only [Q,mem_union,plan_X,plan_W] using hx
  refine ⟨idx,lay,virtual_add R old (virtual_pos R lay mp) ?_ ?_ lay.pad
    (fun x => idx x.2) (carry_virtual T H idx virt) ?_⟩
  · rintro (z | f) hf
    · exact (inl_notMem_vertical _ z hf).elim
    refine ⟨trivial,?_,?_,mem_product.mpr ⟨mem_univ _,(ends f).1⟩,
      mem_product.mpr ⟨mem_univ _,(ends f).2.1⟩⟩
    · simp [R,slotFrame,frame]
    · exact Prod.ext (Subsingleton.elim _ _) (ends f).2.2
  · intro x hx y hy
    exact (card_le_card inter_subset_left).trans (mult x (point x hx) y (point y hy))
  · rintro (z | f) hf x _ i
    · exact (inl_notMem_vertical _ z hf).elim
    change decide (idx x.2 = some i) = true ↔ _
    exact decide_eq_true_iff

end
end MultiTotal.Switch

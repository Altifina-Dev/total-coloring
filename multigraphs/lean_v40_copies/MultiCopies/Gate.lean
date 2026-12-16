import MultiCopies.Legal
import MultiComparison.Layout

/-! The artificial label can be chosen before adding the vertical
names. At each padding vertex the virtual label is distinct, since
the initial virtual degree is positive there. -/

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

omit [Fintype K] [DecidableEq K] [DecidableEq F] [Fintype J] in
theorem virtual_pos (h : T.Layout Y L η θ) (mp : 0 < T.μ) :
    ∀ x ∈ T.pad, 0 < (G.star (T.A ∩ T.virtual) x).card := by
  intro x hx
  by_contra! empty
  have sub : G.star T.A x ⊆ G.star (T.A \ T.virtual) x := by
    intro e he
    obtain ⟨hit,inc⟩ := G.mem_star.mp he
    refine G.mem_star.mpr ⟨mem_sdiff.mpr ⟨hit,fun hv => ?_⟩,inc⟩
    exact empty.not_gt (card_pos.mpr ⟨e,G.mem_star.mpr ⟨mem_inter.mpr ⟨hit,hv⟩,inc⟩⟩)
  have lower := (h.regular x (mem_union_left _ (h.pad hx))).symm.trans_le (card_le_card sub)
  have upper := (Nat.cast_le.mpr lower).trans (h.other x hx)
  have one : (1:ℝ) ≤ T.μ := by exact_mod_cast mp
  exact (div_lt_self (Nat.cast_pos.mpr Y.positive) (by linarith only [one] :
    (1:ℝ) < 100*T.μ)).not_ge upper

def artLab (idx : V → Option (Fin p)) (x : K × V) (_ : F) (i : Fin p) :=
  decide (idx x.2 = some i)

omit [Fintype V] [DecidableEq V] [Fintype E] [Fintype J] in
theorem carry_index {A : Finset E} (idx : V → Option (Fin p))
    (art : ∀ x, x ∈ P.X ∨ x ∈ P.W → ∃ i, idx x = some i ∧ P.cl T.A x i = 0 ∧
      ∀ U ⊆ A, P.cl U x i = (G.star (U \ U.filter P.realEdge) x).card) :
    ∀ y, y ∈ (Q).X ∨ y ∈ (Q).W → ∃ i, idx y.2 = some i ∧ (Q).cl (D).A y i = 0 ∧
      ∀ S ⊆ copies K F A, (Q).cl S y i =
        ((graph G H).star (S \ S.filter (Q).realEdge) y).card := by
  rintro ⟨k,x⟩ hx
  simp only [plan_X,plan_W] at hx
  obtain ⟨i,hi,zero,all⟩ := art x hx
  refine ⟨i,hi,?_,?_⟩
  · exact (plan_cl P H real lab T.A k x i).trans zero
  intro S hs
  rw [plan_cl_slice P H real lab hs,star_slice_art P H real lab hs]
  exact all _ (edgeSlice_sub hs k)

end
end MultiTotal.Layers

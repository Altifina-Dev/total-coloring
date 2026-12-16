import MultiCopies.Join

/-! Keeping the old virtual class index on copies of the original
working set. The second summand of the graph is still unused. -/

namespace MultiTotal.Switch

open Finset Division Layers
open scoped Classical
noncomputable section

variable {V E F K J C : Type} {G : Graph V E} {p : ℕ} [Fintype K]
    {P : Plan G J p} (T : Frame P C) (H : Graph (K × V) F)
    [DecidableEq K] [DecidableEq E] [DecidableEq F]

def slotFrame (idx : V → Option (Fin p)) [Fintype F] :=
  frame T H (fun _ => True) (artLab idx) univ

theorem carry_virtual [Fintype F] {A : Finset E} (idx : V → Option (Fin p))
    (virt : ∀ x ∈ T.pad, ∃ i, idx x = some i ∧ P.cl T.A x i = (G.star (T.A ∩ T.virtual) x).card ∧
      ∀ D ⊆ A, P.cl D x i = (G.star (D ∩ T.virtual) x).card) :
    let R := slotFrame T H idx
    let Q := plan P H (fun _ => True) (artLab idx)
    ∀ x ∈ R.pad, ∃ i, idx x.2 = some i ∧
      Q.cl R.A x i = ((graph G H).star (R.A ∩ R.virtual) x).card ∧
      ∀ D ⊆ copies K F A, Q.cl D x i = ((graph G H).star (D ∩ R.virtual) x).card := by
  intro R Q
  rintro ⟨k,x⟩ hx
  obtain ⟨i,hi,ok,all⟩ := virt x (mem_product.mp hx).2
  refine ⟨i,hi,?_,?_⟩
  · change Q.cl (copies K F T.A) (k,x) i =
      ((graph G H).star (copies K F T.A ∩ R.virtual) (k,x)).card
    unfold Q R slotFrame
    rw [plan_cl,star_slice_virtual T H _ _ _ (Subset.refl _),edgeSlice_copies]
    exact ok
  · intro D sub
    unfold Q R slotFrame
    rw [plan_cl_slice P H _ _ sub,star_slice_virtual T H _ _ _ sub]
    exact all _ (edgeSlice_sub sub k)

end
end MultiTotal.Switch

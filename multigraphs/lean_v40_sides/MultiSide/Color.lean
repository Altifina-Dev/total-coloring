import MultiSide.Recover

/-! The colored assembly retains the chosen sides, even after the
unused padding graph is discarded. -/

namespace MultiTotal.Side

open Attach Finset
open scoped Classical
noncomputable section

variable {V E Z D I : Type} [Fintype V] [Fintype Z] [Fintype E] [Fintype D]
    [Fintype I] {G : Graph V E} {K : Graph Z D} {j : V ↪ Z}
    {p : ℕ} {θ b : ℝ} {S U W : I → Finset V} {s : I → ℤ} {paired : I → Prop}

def Colored (G : Graph V E) (S U W : I → Finset V) (paired : I → Prop)
    (s : I → ℤ) (p : ℕ) (θ b : ℝ) : Prop :=
  ∃ (C F : I → Type) (_ : ∀ i, Fintype (C i)) (_ : ∀ i, Fintype (F i))
    (loc : V → Option (Σ i, C i)) (sep : Separate G loc) (H : ∀ i, Graph (C i) (F i)),
    Placement G S U W paired s p θ b loc H ∧ Nonempty ((assemble G loc sep H).Painting (Fin p))

theorem projected (h : Projection G K j)
    (full : ∀ i, ∀ x ∈ S i, ∀ e, K.Inc (j x) e → ∃ t, h.name t = e)
    (before : Before K (fun i => (S i).map j) p θ)
    (parts : ∀ i, paired i → S i = U i ∪ W i)
    (plans : ∀ i, LocalPlan K ((S i).map j) ((U i).map j) ((W i).map j)
      (paired i) (s i) p θ b) :
    Colored G S U W paired s p θ b := by
  obtain ⟨C,F,fin,inst,loc,sep,H,place⟩ :=
    Side.place before (fun i hi => by rw [parts i hi,map_union]) plans
  obtain ⟨c,ok,_⟩ := Attach.color K loc sep H before place.parts place.stays place.model
  let M : (assemble K loc sep H).Painting (Fin p) :=
    ⟨c,fun {x _ _} a b => ok x ((assemble K loc sep H).mem_star.mpr ⟨mem_univ _,a⟩)
      ((assemble K loc sep H).mem_star.mpr ⟨mem_univ _,b⟩)⟩
  exact ⟨C,F,fin,inst,loc ∘ j,h.separate loc sep,H,
    recover h S U W paired s full place,h.assembled loc sep H M⟩

end
end MultiTotal.Side

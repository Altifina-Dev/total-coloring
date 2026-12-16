import MultiReplacement.Ready
import MultiReplacement.Estimate

/-! Simultaneous selection of the local graphs, their attachment
and a proper coloring of the resulting multigraph. -/

namespace MultiTotal.Replacement

open Finset Attach
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {G : Graph V E}
    {S : I → Finset V} {p d μ k n : ℕ} {g θ θ₁ γ : ℝ}

/-- The witnesses retain all added edge colors for the subsequent
balancing and division of the late colors. -/
def Colored (G : Graph V E) (S : I → Finset V) (p : ℕ) (θ : ℝ) : Prop :=
  ∃ (C F : I → Type) (_ : ∀ i, Fintype (C i)) (_ : ∀ i, Fintype (F i))
    (loc : V → Option (Σ i, C i)) (sep : Separate G loc) (H : ∀ i, Graph (C i) (F i))
    (c : E ⊕ (Σ i, F i) → Fin p),
    (∀ i, part loc i = S i) ∧ stays loc = Odd.untouched S ∧
    (∀ i, 2 ≤ Fintype.card (C i)) ∧
    (∀ i, Model (H i) p p (load G loc i) θ) ∧
    (∀ y, Set.InjOn c ((assemble G loc sep H).star univ y)) ∧
    ∀ x, Set.InjOn (fun e => c (.inl e)) (G.star univ x)

variable [DecidableEq V] [DecidableEq E] {W : Finset V} {R : Finset E}

theorem Before.route_color (h : Before G W R S p d μ k n g θ θ₁ γ)
    {C F : I → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (F i)]
    (f : ∀ i, V → C i) (H : ∀ i, Graph (C i) (F i))
    (big : ∀ i, 2 ≤ Fintype.card (C i))
    (ok : ∀ i e, G.a e ∈ S i → G.b e ∈ S i → f i (G.a e) ≠ f i (G.b e))
    (data : ∀ i, Model (H i) p p (sumAt G (S i) (f i)) θ) :
    ∃ (sep : Separate G (route S f h.apart)) (c : E ⊕ (Σ i, F i) → Fin p),
      (∀ y, Set.InjOn c ((assemble G (route S f h.apart) sep H).star univ y)) ∧
      ∀ x, Set.InjOn (fun e => c (.inl e)) (G.star univ x) := by
  let loc := route S f h.apart
  have sep : Separate G loc := route_separate G S f h.apart ok
  refine ⟨sep,color G loc sep H h (route_part S f h.apart) (route_stays S f h.apart) big ?_⟩
  intro i
  have eq : load G loc i = sumAt G (S i) (f i) := funext (route_load G S f h.apart i)
  rw [eq]
  exact data i

theorem Before.attach (h : Before G W R S p d μ k n g θ θ₁ γ) (localData : ∀ i, Ready G (S i) p θ) :
    Colored G S p θ := by
  unfold Ready at localData
  choose C fin f good using localData
  let : ∀ i, Fintype (C i) := fin
  have big : ∀ i, 2 ≤ Fintype.card (C i) := fun i => (good i).1
  let loc := route S f h.apart
  have sep : Separate G loc := route_separate G S f h.apart (fun i => (good i).2.1)
  have parts : ∀ i, part loc i = S i := route_part S f h.apart
  have stay : stays loc = Odd.untouched S := route_stays S f h.apart
  have exist (i : I) : Available p p θ (load G loc i) := by
    have eq : load G loc i = sumAt G (S i) (f i) :=
      funext (route_load G S f h.apart i)
    rw [eq]
    exact (good i).2.2
  unfold Available at exist
  choose F inst H data using exist
  let : ∀ i, Fintype (F i) := inst
  obtain ⟨c,ok⟩ := color G loc sep H h parts stay big data
  exact ⟨C,F,fin,inst,loc,sep,H,c,parts,stay,big,data,ok⟩

omit [DecidableEq V] [DecidableEq E] in
theorem Colored.original (h : Colored G S p θ) :
    ∃ c : E → Fin p, ∀ x, Set.InjOn c (G.star univ x) := by
  obtain ⟨_,_,_,_,_,_,_,c,_,_,_,_,_,ok⟩ := h
  exact ⟨fun e => c (.inl e),ok⟩

end
end MultiTotal.Replacement

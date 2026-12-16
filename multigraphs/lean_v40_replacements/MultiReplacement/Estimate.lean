import MultiReplacement.Before
import MultiReplacement.Outside
import MultiReplacement.Marked
import MultiFinal.StructureAttach
import MultiFinal.Result

/-! The local models, the actual boundary counts and the surviving
marked incidences give the odd-set inequality on the assembled graph. -/

namespace MultiTotal.Replacement

open Finset Attach
open scoped Classical
noncomputable section

variable {V E I : Type} {C F : I → Type}
    (G : Graph V E) (loc : V → Option (Σ i, C i)) (sep : Separate G loc)
    (H : ∀ i, Graph (C i) (F i))
    [Fintype V] [Fintype E] [Fintype I] [∀ i, Fintype (C i)] [∀ i, Fintype (F i)]
    [DecidableEq V] [DecidableEq E] {W : Finset V} {R : Finset E}
    {S : I → Finset V} {p d μ k n : ℕ} {g θ θ₁ γ : ℝ}

local notation "A" => assemble G loc sep H
local notation "B" => block V C

theorem final_graph (h : Before G W R S p d μ k n g θ θ₁ γ)
    (parts : ∀ i, part loc i = S i) (stay : stays loc = Odd.untouched S)
    (big : ∀ i, 2 ≤ Fintype.card (C i))
    (data : ∀ i, Model (H i) p p (load G loc i) θ) :
    FinalStep.FinalGraph (A) (B) ((W ∩ stays loc).map Function.Embedding.inl)
      p μ θ θ₁ k := by
  refine ⟨FinalStep.assembled_degree G loc sep H h.positive (fun x _ => h.degree x)
    (cuts := fun _ => p) data,thin G loc sep H h.thin,block_disjoint V C,
    fun i => FinalStep.shape G loc sep H i (big i) (data i),
    exposed G loc sep H ?_,tiny G loc sep H W h.tiny,regular G loc sep H W ?_⟩
  · intro i
    rw [parts]
    exact h.exposed i
  · intro x hx i
    rw [parts]
    rw [stay] at hx
    exact h.room x (mem_inter.mp hx).1 (mem_inter.mp hx).2 i

theorem color (h : Before G W R S p d μ k n g θ θ₁ γ)
    (parts : ∀ i, part loc i = S i) (stay : stays loc = Odd.untouched S)
    (big : ∀ i, 2 ≤ Fintype.card (C i))
    (data : ∀ i, Model (H i) p p (load G loc i) θ) :
    ∃ c : E ⊕ (Σ i, F i) → Fin p,
      (∀ y, Set.InjOn c ((A).star univ y)) ∧
      ∀ x, Set.InjOn (fun e => c (.inl e)) (G.star univ x) := by
  have middle := marked_estimate G loc sep H W R h.compensation h.gap h.size h.power
  have graph := final_graph G loc sep H h parts stay big data
  obtain ⟨c,ok⟩ := (graph.estimate h.scale middle).color h.positive
  exact ⟨c,ok,restore G loc sep H ok⟩

end
end MultiTotal.Replacement

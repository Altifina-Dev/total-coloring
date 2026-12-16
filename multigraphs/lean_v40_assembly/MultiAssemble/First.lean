import MultiAssemble.Local
import MultiAssemble.Estimates
import MultiAssemble.ExteriorColors
import MultiType.Filled

/-! Local readiness for every core in the first family.
The slot assignment and the walk counts refer to the same retained vertices. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection Assemble
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J p r : ℕ} {α q : ℕ → ℝ} {β γ z a : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

local notation "P" => X.later.hostParts (X.later.tests c) X.bound X.positive X.first

variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G D) → Fin r ⊕ Fin p}
    {v u : V → (Fin r ⊕ Fin p)}

theorem first_application (concl : X.Conclusions c (weightThreshold z))
    (sc : Slots.Scale D p a z c.lam c.ρ (a/4/20) c.θ (3*Selection.rate N n))
    (ch : Assemble.Choices a q) (large : Assemble.Large N J D a z q)
    (width : 100*z ≤ a/400) (mu : G.mu ≤ 2)
    (all : X.AllColors c q A f v u) (e : (Fin r ⊕ Fin p) ≃ Fin (D+2))
    (S : Finset V) (hs : S ∈ X.A) :
    ∃ r : CoreScale, (G.first_retain S (fun x => Assemble.palette A v u e x.val)).Ready
      theorem_2_4 r := by
  obtain ⟨order, _, _, _, _, walk⟩ := concl.1 S hs
  have room := base_room ch large width (sc.orders order).1
  let i : ↥X.A ⊕ X.later.idx := .inl ⟨S,hs⟩
  have first : X.targetPart c i := X.first_target c ⟨S,hs⟩
  have kept : G.retainedPart (P) i = G.inside S := G.retained_ordinary (P) i rfl
  refine ⟨base, G.first_ready S (Slots.palette A v u) e theorem_2_4 base mu room.order
    ?_ (all.target.ordinary i first rfl) ?_ ?_ ?_⟩
  · intro x hx
    rw [← kept]
    exact (all.target.sizes i first x hx).1
  · intro x hx
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact (all.target.sizes i first x hx).2.trans room.row
  · intro l
    apply (all.target.missing i first l).trans
    apply le_trans _ room.col
    split
    · exact le_rfl
    · linarith only [mul_nonneg sc.limits.root (Nat.cast_nonneg (α := ℝ) D)]
  · intro _ x y _
    exact walk (D+2) (fun x => Assemble.palette A v u e x.val) x y

end
end MultiTotal.Graph.Extraction

import MultiPlacement.Names

/-! Any restriction that keeps the original uncolored names
and removes every other incidence at each selected part
projects the assembly to the original graph. -/

namespace MultiTotal.Placement

open Finset Graph TotalColoring.Host Physical
open scoped Classical
noncomputable section

variable {V E I J : Type} {P : Parts I V} [Fintype V] [Fintype E]
    (C : Grouping P J) (G : Graph V E) {N d r : ℕ} (Q : G.PadGraphs C.pads N d)

local notation "T" => vertices C G N d
local notation "H" => expanded C G Q
local notation "v" => orig C G N d
local notation "A" => activeGraph C G Q
local notation "O" => reserved C G Q (base C G Q)

variable {K : Type}

set_option maxHeartbeats 420000 in
theorem project (Y D : Finset (H).EdgeType) (S : K → Finset V)
    (sub : D ⊆ Y)
    (kept : ∀ e ∈ O, e ∈ Y → e ∈ D)
    (raw : ∀ l, ∀ x ∈ S l, (H).star D (v x) ⊆ O) :
    ∃ h : Attach.Projection (G.spanning (names C G Q Y)) ((H).spanning D) v,
      ∀ l, ∀ x ∈ S l, ∀ e, ((H).spanning D).Inc (v x) e → ∃ t, h.name t = e := by
  let L := names C G Q Y
  let a (e : L) : ↥(G.keptEdges P) := ⟨e.val,names_sub C G Q Y e.property⟩
  let g (e : L) : D := ⟨edge C G Q (a e),
    kept _ ((original C G Q _).mpr ⟨_,rfl⟩) ((at_name C G Q Y (a e)).mp e.property)⟩
  have inj : Function.Injective g := by
    intro e t eq
    have same : edge C G Q (a e) = edge C G Q (a t) := congrArg Subtype.val eq
    exact Subtype.ext (congrArg (fun q : G.keptEdges P => q.val) ((edge C G Q).injective same))
  let h : Attach.Projection (G.spanning L) ((H).spanning D) v :=
    ⟨⟨g,inj⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨h,?_⟩
  intro l x hx e inc
  obtain ⟨q,eq⟩ := (original C G Q _).mp (raw l x hx ((H).mem_star.mpr ⟨e.property,inc⟩))
  have mem : q.val ∈ L := (at_name C G Q Y q).mpr (eq.symm ▸ sub e.property)
  exact ⟨⟨q.val,mem⟩,Subtype.ext eq⟩

end
end MultiTotal.Placement

import MultiGrouped.Restrict
import MultiStages.LiftNames

/-!
Only the selected parts receive padding. Restricting the family
restores some original edges that are still retained inside the
other parts. Remove precisely these names from the padded host.
-/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (P : Parts I V) (K : Finset I) (opp : ∀ i ∈ K, P.opposite i ∈ K)
    {N d : ℕ} (J : G.PadGraphs (subParts P K opp) N d)

local notation "R" => (subParts P K opp)

def activePad : Finset (G.padHost R J).EdgeType :=
  univ.filter fun e => match e with
    | .inl (.inl a) => a.val ∈ G.keptEdges P
    | _ => True

@[simp] theorem activePad_original (e : G.keptEdges R) :
    Sum.inl (Sum.inl e) ∈ G.activePad P K opp J ↔ e.val ∈ G.keptEdges P := by
  rw [activePad, mem_filter, and_iff_right (mem_univ _)]

@[simp] theorem activePad_port
    (e : (portGraph V (G.PadExtra R N d) (G.padPeer R (d := d))
      (G.padPeer_involutive R) (G.padPeer_ne R)).edgeSet) :
    Sum.inl (Sum.inr e) ∈ G.activePad P K opp J := by
  rw [activePad, mem_filter, and_iff_right (mem_univ _)]
  trivial

@[simp] theorem activePad_virtual
    (e : (TotalColoring.Host.join (G.padEmbed R N d) J).edgeSet) :
    Sum.inr e ∈ G.activePad P K opp J := by
  rw [activePad, mem_filter, and_iff_right (mem_univ _)]
  trivial

def activeOriginal : ↥(G.keptEdges P) ↪ ↥(G.activePad P K opp J) where
  toFun e := ⟨.inl (.inl ⟨e.val,G.keptEdges_subParts P K opp e.property⟩),
    (G.activePad_original P K opp J _).mpr e.property⟩
  inj' := by
    rintro ⟨e,he⟩ ⟨f,hf⟩ eq
    simpa only [Subtype.mk.injEq,Sum.inl.injEq] using eq

theorem activeOriginal_val (e : G.keptEdges P) :
    (G.activeOriginal P K opp J e).val =
      G.keptName R J ⟨e.val,G.keptEdges_subParts P K opp e.property⟩ := rfl

@[simp] theorem activeOriginal_a (e : G.keptEdges P) :
    (G.padHost R J).a (G.activeOriginal P K opp J e).val = .inl (G.a e.val) := rfl

@[simp] theorem activeOriginal_b (e : G.keptEdges P) :
    (G.padHost R J).b (G.activeOriginal P K opp J e).val = .inl (G.b e.val) := rfl

@[simp] theorem activeOriginal_inc (x : V) (e : G.keptEdges P) :
    (G.padHost R J).Inc (.inl x) (G.activeOriginal P K opp J e).val ↔ G.Inc x e.val :=
  G.keptName_inc R J x ⟨e.val,G.keptEdges_subParts P K opp e.property⟩

end
end MultiTotal.Graph

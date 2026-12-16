import MultiTotalNext.PadLabels
import MultiTotalNext.PadSelected
import MultiTotalNext.RoundLabels

/-!
## Labels on the constructed host

The labels use the original boundary edge copies. The threshold at an
exterior vertex counts the original edges to the entire core. Each of
the two shores of a heavy bipartite core then has its own class.
-/

namespace MultiTotal

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

namespace PadClasses

variable {V E I : Type} [Fintype E] {G : Graph V E} (C : PadClasses G I)

theorem mem_shore {x : V} {i : I} {e : E} : e ∈ C.shore x i ↔
    G.Inc x e ∧ C.original e ∧ G.other x e ∈ C.parts.part i := by
  simp [shore]

theorem mem_core {x : V} {i : I} {e : E} : e ∈ C.core x i ↔
    e ∈ C.shore x i ∨ e ∈ C.shore x (C.parts.opposite i) := mem_union

variable [Fintype I] {d : ℕ} {τ : ℝ} {lab : V → E → Label τ} {C}

theorem Refines.count [DecidableEq E] (h : C.Refines τ d lab) {x : V} (hx : C.exterior x)
    {i : I} (hi : i ∈ C.heavy τ d x) {e : E} (he : e ∈ C.shore x i) (R : Finset E) :
    Factor.classCount G lab R x (lab x e) = (R ∩ C.shore x i).card := by
  apply congrArg Finset.card
  ext f
  rw [mem_filter, mem_inter, G.mem_star, eq_comm (a := lab x f), h.exact_shore x hx i hi e he f]
  exact ⟨fun ⟨⟨hr, _⟩, hf⟩ => ⟨hr, hf⟩, fun ⟨hr, hf⟩ => ⟨⟨hr, (C.mem_shore.mp hf).1⟩, hf⟩⟩

end PadClasses

namespace Graph

variable {V E I : Type} [Fintype E] (G : Graph V E) (P : Parts I V)
    {d N : ℕ} (J : G.PadGraphs P N d)

abbrev EdgeType {W F : Type} (_ : Graph W F) := F

def hostReal : (G.padHost P J).EdgeType → Prop
  | .inl (.inl _) => True
  | _ => False

def hostSides : Parts I (G.PadVertex P N d) where
  part i := (P.part i).map Function.Embedding.inl
  opposite := P.opposite
  inv := P.inv
  disjoint i j ne := by
    refine disjoint_left.mpr fun x hi hj => ?_
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hi
    obtain ⟨v, hv, eq⟩ := mem_map.mp hj
    exact disjoint_left.mp (P.disjoint i j ne) hu (Sum.inl.inj eq ▸ hv)

def hostClasses (small : I → Prop) : PadClasses (G.padHost P J) I where
  parts := G.hostSides P
  original := G.hostReal P J
  exterior v := ∃ x, v = .inl x ∧ P.exterior x
  undersized i := 2 * (P.part i).card < d + 2
  small := small

variable [Fintype V] [Fintype I] (small : I → Prop)

theorem hostShore_mem (x : V) (i : I) (e : G.keptEdges P) :
    Sum.inl (Sum.inl e) ∈ (G.hostClasses P J small).shore (.inl x) i ↔
      G.Inc x e.val ∧ G.other x e.val ∈ P.part i := by
  rw [PadClasses.mem_shore]
  have inc : (G.padHost P J).Inc (.inl x) (.inl (.inl e)) ↔ G.Inc x e.val := by
    change (Sum.inl (G.a e.val) = (Sum.inl x : G.PadVertex P N d) ∨
      Sum.inl (G.b e.val) = (Sum.inl x : G.PadVertex P N d)) ↔ _
    simp [Inc]
  have eq : (G.padHost P J).other (.inl x) (.inl (.inl e)) = .inl (G.other x e.val) := by
    unfold other
    have a : (G.padHost P J).a (.inl (.inl e)) = .inl (G.a e.val) := rfl
    have b : (G.padHost P J).b (.inl (.inl e)) = .inl (G.b e.val) := rfl
    rw [a, b]
    by_cases h : G.a e.val = x <;> simp [h]
  rw [inc, eq]
  simp [hostClasses, hostReal, hostSides]

theorem hostShore_orig {x : G.PadVertex P N d} {i : I} {e : (G.padHost P J).EdgeType}
    (he : e ∈ (G.hostClasses P J small).shore x i) :
    ∃ f : G.keptEdges P, e = .inl (.inl f) := by
  have real : G.hostReal P J e := ((G.hostClasses P J small).mem_shore.mp he).2.1
  rcases e with (f | f) | f
  · exact ⟨f, rfl⟩
  · exact False.elim real
  · exact False.elim real

theorem hostCore_mem (x : V) (i : I) (e : G.keptEdges P) :
    Sum.inl (Sum.inl e) ∈ (G.hostClasses P J small).core (.inl x) i ↔
      G.Inc x e.val ∧ G.other x e.val ∈ P.part i ∪ P.part (P.opposite i) := by
  rw [PadClasses.mem_core, hostShore_mem, hostShore_mem, mem_union, and_or_left]
  rfl

theorem hostCore_count {x : V} (hx : P.exterior x) (i : I) :
    (((G.hostClasses P J small).core (.inl x) i).card : ℝ) =
      G.edgeTo (P.part i ∪ P.part (P.opposite i)) x := by
  rw [G.edgeTo_star, Nat.cast_inj]
  symm
  let L := (G.star univ x).filter fun e => G.other x e ∈ P.part i ∪ P.part (P.opposite i)
  have keep (e : E) (he : e ∈ L) : e ∈ G.keptEdges P := by
    have mem := (mem_filter.mp he).1
    rw [← G.kept_exterior P hx] at mem
    exact (G.mem_star.mp mem).1
  refine card_bij (fun e he => .inl (.inl (⟨e, keep e he⟩ : G.keptEdges P))) ?_ ?_ ?_
  · intro e he
    rw [G.hostCore_mem]
    obtain ⟨h, p⟩ := mem_filter.mp he
    exact ⟨(G.mem_star.mp h).2, p⟩
  · intro e _ f _ eq
    exact congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj eq))
  · intro e he
    obtain ⟨f, rfl⟩ := ((G.hostClasses P J small).mem_core.mp he).elim (G.hostShore_orig P J small)
      (G.hostShore_orig P J small)
    obtain ⟨inc, mem⟩ := (G.hostCore_mem P J small x i f).mp he
    exact ⟨f.val, mem_filter.mpr ⟨G.mem_star.mpr ⟨mem_univ _, inc⟩, mem⟩, rfl⟩

end Graph
end
end MultiTotal

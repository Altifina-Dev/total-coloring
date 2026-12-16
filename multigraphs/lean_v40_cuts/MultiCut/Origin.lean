import MultiCut.Copy
import MultiReserve.Common

/-! The ambient graph contains the active names and a second copy
of all the original names. For the restored graph use an active
name whenever one exists and the other copy only for a retained
internal edge. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve Factor
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    (G : Graph V E) (P : Parts I V) {d N r h j k : ℕ} (Q : G.PadGraphs P N d)
    {γ η l u t L θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

def original (N d : ℕ) : V ↪ ↥(active G P N d) where
  toFun x := ⟨Sum.inl x, (mem_active G P).mpr (.inr rfl)⟩
  inj' _ _ h := Sum.inl.inj (congrArg Subtype.val h)

def originalGraph (N d : ℕ) : Graph (↥(active G P N d)) E where
  a e := original G P N d (G.a e)
  b e := original G P N d (G.b e)
  ne e h := G.ne e ((original G P N d).injective h)

abbrev ambient := (H₀).overlay (originalGraph G P N d)

def activeName (e : ↥(G.keptEdges P)) : ↥((H).inside (X)) := by
  refine ⟨G.keptName P Q e,?_⟩
  simp only [Graph.inside, mem_filter, mem_univ, true_and, mem_active]
  exact ⟨.inr rfl, .inr rfl⟩

def restoreFun (e : E) : (H₀).EdgeType ⊕ E :=
  if h : e ∈ G.keptEdges P then Sum.inl (activeName G P Q ⟨e,h⟩) else Sum.inr e

def restoreName : E ↪ (ambient G P Q).EdgeType where
  toFun := restoreFun G P Q
  inj' := by
    intro e f eq
    unfold restoreFun at eq
    split at eq <;> split at eq
    · have h := congrArg Subtype.val (Sum.inl.inj eq)
      exact congrArg Subtype.val ((G.keptName P Q).injective h)
    · contradiction
    · contradiction
    · exact Sum.inr.inj eq

theorem restored_copy :
    Walk.Copy G (ambient G P Q) (original G P N d) (restoreName G P Q) := by
  constructor
  · intro e
    change (ambient G P Q).a (restoreFun G P Q e) = _
    unfold restoreFun
    split <;> rfl
  · intro e
    change (ambient G P Q).b (restoreFun G P Q e) = _
    unfold restoreFun
    split <;> rfl

def restoredNames := univ.map (restoreName G P Q)

def fromActive (R : Finset (H₀).EdgeType) : Finset (ambient G P Q).EdgeType :=
  R.map Function.Embedding.inl

theorem missing_name {e : (ambient G P Q).EdgeType}
    (inK : e ∈ restoredNames G P Q) (out : e ∉ fromActive G P Q univ) :
    ∃ a : E, e = Sum.inr a ∧ ∃ i, a ∈ G.retainedPart P i := by
  obtain ⟨a,_,rfl⟩ := mem_map.mp inK
  by_cases ha : a ∈ G.keptEdges P
  · have eq : restoreName G P Q a = Sum.inl (activeName G P Q ⟨a,ha⟩) :=
      by change restoreFun G P Q a = _; rw [restoreFun, dite_eq_left ha]
    exact (out (mem_map.mpr ⟨_,mem_univ _,eq.symm⟩)).elim
  · have eq : restoreName G P Q a = Sum.inr a := by
      change restoreFun G P Q a = _
      rw [restoreFun, dite_eq_right ha]
    refine ⟨a,eq,?_⟩
    by_contra! h
    exact ha (@mem_filter E (fun a => ∀ i, a ∉ G.retainedPart P i)
      (fun _ => Classical.propDecidable _) univ a |>.mpr ⟨mem_univ _,h⟩)

end
end MultiTotal.Stage

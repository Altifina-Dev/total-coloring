import MultiTotal.Balance
import TotalColoring.LateComplete
import Mathlib.Algebra.Group.Fin.Basic

/-!
## A simple graph for a coloring of named edges

For each edge take two rows of r new vertices. Join every opposite pair
except the pair of zeros. The two zeros attach to the original endpoints.
The edge name is part of every new vertex, so parallel edges stay separate.
A cyclic Latin square with the original color at the missing entry gives
a covering family of matchings.
-/

namespace MultiTotal.Graph.Expansion

open TotalColoring.Oriented.System
open scoped Classical
noncomputable section

abbrev Vertex (V E : Type) (r : ℕ) := V ⊕ E × Bool × Fin r

variable {V E : Type} {G : Graph V E} {r : ℕ} [NeZero r]

def port (G : Graph V E) (e : E) (s : Bool) : V := cond s (G.a e) (G.b e)

theorem port_inc (G : Graph V E) (e : E) (s : Bool) : G.Inc (port G e s) e := by
  cases s
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem port_of_inc {e : E} {x : V} (h : G.Inc x e) : ∃ s, x = port G e s := by
  rcases h with rfl | rfl
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

private theorem port_inj {e : E} {s t : Bool} (h : port G e s = port G e t) : s = t := by
  cases s <;> cases t
  · rfl
  · exact ((G.ne e) h.symm).elim
  · exact ((G.ne e) h).elim
  · rfl

variable (A : G.Painting (Fin r))

def mark (c : Fin r) : Vertex V E r → Vertex V E r → Prop
  | .inl _, .inl _ => False
  | .inl x, .inr (e,s,i) => x = port G e s ∧ i = 0 ∧ c = A.color e
  | .inr (e,s,i), .inl x => x = port G e s ∧ i = 0 ∧ c = A.color e
  | .inr (e,s,i), .inr (f,t,j) =>
      f = e ∧ t = !s ∧ (i ≠ 0 ∨ j ≠ 0) ∧ c = A.color e + i + j

private theorem reverse {c : Fin r} {x y : Vertex V E r} (h : mark A c x y) :
    mark A c y x := by
  rcases x with (x | ⟨e,s,i⟩) <;> rcases y with (y | ⟨f,t,j⟩)
  · exact h
  · exact h
  · exact h
  · simp only [mark] at h ⊢
    obtain ⟨rfl,rfl,ne,rfl⟩ := h
    exact ⟨rfl,(Bool.not_not _).symm,ne.symm,add_right_comm _ _ _⟩

private theorem mixed {c a i j : Fin r} (zero : i = 0) (old : c = a)
    (ne : i ≠ 0 ∨ j ≠ 0) (new : c = a + i + j) : False := by
  subst i
  apply ne.resolve_left (by simp)
  have eq : a + j = a + 0 := by simpa using new.symm.trans old
  exact add_left_cancel eq

private theorem unique {c : Fin r} {x y z : Vertex V E r}
    (hy : mark A c x y) (hz : mark A c x z) : y = z := by
  rcases x with (x | ⟨e,s,i⟩)
  · rcases y with (y | ⟨e,s,i⟩)
    · exact False.elim hy
    rcases z with (z | ⟨f,t,j⟩)
    · exact False.elim hz
    simp only [mark] at hy hz
    obtain ⟨rfl,rfl,rfl⟩ := hy
    obtain ⟨same,rfl,col⟩ := hz
    have inc := port_inc G f t
    rw [← same] at inc
    have ef := A.proper (port_inc G e s) inc col
    subst f
    rw [port_inj same]
  · rcases y with (y | ⟨f,t,j⟩) <;> rcases z with (z | ⟨g,u,k⟩) <;>
      simp only [mark] at hy hz
    · rw [hy.1,hz.1]
    · exact (mixed hy.2.1 hy.2.2 hz.2.2.1 hz.2.2.2).elim
    · exact (mixed hz.2.1 hz.2.2 hy.2.2.1 hy.2.2.2).elim
    · rw [hy.1,hz.1,hy.2.1,hz.2.1,add_left_cancel (hy.2.2.2.symm.trans hz.2.2.2)]

private theorem color {c d : Fin r} {x y : Vertex V E r}
    (h : mark A c x y) (k : mark A d x y) : c = d := by
  rcases x with (x | ⟨e,s,i⟩) <;> rcases y with (y | ⟨f,t,j⟩)
  · exact False.elim h
  · exact h.2.2.trans k.2.2.symm
  · exact h.2.2.trans k.2.2.symm
  · exact h.2.2.2.trans k.2.2.2.symm

def graph : SimpleGraph (Vertex V E r) where
  Adj x y := ∃ i, mark A i x y
  symm.symm _ _ h := by
    obtain ⟨i,h⟩ := h
    exact ⟨i,reverse A h⟩
  loopless.irrefl x h := by
    obtain ⟨c,h⟩ := h
    rcases x with (x | ⟨e,s,i⟩)
    · exact h
    · cases s <;> simp [mark] at h

def classes : Classes (graph A) (Fin r) where
  edge := mark A
  sub := fun {i _ _} h => ⟨i,h⟩
  symm := reverse A
  unique := unique A
  color := color A

theorem cover : (classes A).covers := fun _ _ h => h

theorem attached (e : E) (s : Bool) :
    (classes A).edge (A.color e) (.inl (port G e s)) (.inr (e,s,0)) :=
  ⟨rfl,rfl,rfl⟩

theorem latin (e : E) (s : Bool) (i c : Fin r) :
    ¬ (classes A).free c (.inr (e,s,i)) := by
  intro free
  let j := c - (A.color e + i)
  have eq : c = A.color e + i + j := by unfold j; rw [add_comm, sub_add_cancel]
  by_cases ne : i ≠ 0 ∨ j ≠ 0
  · exact free (.inr (e,!s,j)) ⟨rfl,rfl,ne,eq⟩
  push Not at ne
  exact free (.inl (port G e s)) ⟨rfl,ne.1,by simpa [ne.1,ne.2] using eq⟩

end
end MultiTotal.Graph.Expansion

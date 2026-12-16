import MultiFactors.Relative
import MultiDistribution.Budget

/-! A fixed host for the stages of Proposition 14.3. The potential
names, cells and copy tags do not change during a temporary division.
Only the factor and its regular degree vary. -/

namespace MultiTotal.Division

open Finset Distribution Distribution.Layer
open scoped Classical
noncomputable section

variable {V E J C : Type} {G : Graph V E} {p : ℕ}

structure Frame (P : Plan G J p) (C : Type) where
  tag : V → C
  A : Finset E
  pad : Finset V
  virtual : Finset E
  size : J → ℕ
  D : ℕ
  n : ℕ
  μ : ℕ
  g : ℝ
  ε : ℝ
  a : ℝ
  l : ℝ
  h : ℝ
  cap : ℝ
  wide : ℝ
  close : ℝ

namespace Frame

variable {P : Plan G J p} (T : Frame P C)

variable [Fintype V] [DecidableEq V]

def part (P : Plan G J p) (i : J) (b : Bool) : Finset V :=
  univ.filter fun x => x ∉ P.W ∧ P.cell x = some i ∧ P.side x = b

def assigned (P : Plan G J p) (i : J) : Finset V :=
  P.W.filter fun x => P.cell x = some i

def layer (F : Finset E) (k : ℕ) : Layer G J where
  F := F
  M := P.X ∪ P.W
  L := fun i => part P i true
  R := fun i => part P i false
  size := T.size
  D := T.D
  n := T.n
  k := k
  μ := T.μ
  g := T.g

variable [DecidableEq E]

def copies (F : Finset E) (k : ℕ) : Copies (T.layer F k) C where
  tag := T.tag
  H := F.filter P.realEdge
  pad := T.pad
  virt := F ∩ T.virtual
  ε := T.ε

def cells (F : Finset E) (k : ℕ) : Cells (T.copies F k) where
  A := T.A
  W := assigned P
  home := fun x => (G.star (F.filter P.realEdge) x).filter fun e =>
    G.other x e ∉ P.X ∧ G.other x e ∉ P.W ∧ P.cell (G.other x e) = P.cell x

def budget (F : Finset E) (k : ℕ) : Budget (T.copies F k) :=
  ⟨T.a,T.l,T.h,T.cap,T.wide,T.close⟩

variable {F : Finset E} {k : ℕ}

omit [DecidableEq E] in
theorem mem_B (i : J) (x : V) :
    x ∈ (T.layer F k).B i ↔ x ∉ P.W ∧ P.cell x = some i := by
  simp only [Layer.B,layer,part,mem_union,mem_filter,mem_univ,true_and]
  cases P.side x <;> simp

omit [DecidableEq E] in
theorem groups : Groups (T.layer F k).M (T.layer F k).B := by
  constructor
  · intro i j x hi hj
    exact Option.some.inj (((T.mem_B i x).mp hi).2.symm.trans ((T.mem_B j x).mp hj).2)
  intro x
  change x ∈ P.X ∪ P.W ↔ _
  simp only [mem_union,T.mem_B]
  constructor
  · rintro (a | b) i
    · simp [(P.cells x).mpr a]
    · simp [b]
  intro hx
  by_cases hw : x ∈ P.W
  · exact Or.inr hw
  left
  apply (P.cells x).mp
  cases h : P.cell x with
  | none => rfl
  | some i => exact (hx i ⟨hw,h⟩).elim

theorem mem_U (I : Finset J) (x : V) :
    x ∈ (T.cells F k).U I ↔ ∃ i ∈ I, P.cell x = some i := by
  simp only [Cells.U,reps,Cells.high,mem_union,mem_biUnion,T.mem_B]
  change ((∃ i ∈ I, x ∉ P.W ∧ P.cell x = some i) ∨ ∃ i ∈ I, x ∈ assigned P i) ↔ _
  by_cases hw : x ∈ P.W <;> simp [assigned,hw]

theorem wall [Fintype E] (I : Finset J) :
    P.wall F I = cut G (T.copies F k).H ((T.cells F k).U I) := by
  rw [P.wall_boundary]
  have eq : univ.filter (fun x => ∃ i ∈ I, P.cell x = some i) = (T.cells F k).U I := by
    ext x
    simp only [mem_filter,mem_univ,true_and,T.mem_U]
  rw [eq]
  rfl

end Frame
end
end MultiTotal.Division

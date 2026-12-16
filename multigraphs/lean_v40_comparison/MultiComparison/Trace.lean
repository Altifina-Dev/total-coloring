import MultiFactors.Compare

/-! A trace of one original graph inside a copy of the auxiliary
graph. Boundary names keep their endpoints under the vertex map.
An omitted name is internal to one core, or has both endpoints
outside the region under consideration. -/

namespace MultiTotal.Division.Frame

open Finset Distribution Distribution.Layer
open scoped Classical
noncomputable section

variable {V E J C U B : Type} {G : Graph V E} {p : ℕ} {P : Plan G J p}
    [Fintype V] [DecidableEq V] [DecidableEq E] (T : Frame P C)
    [Fintype U] [DecidableEq U] (H : Graph U B)

def originalSet (f : U → V) (S : Finset V) := univ.filter fun u => f u ∈ S

omit [Fintype V] [DecidableEq U] in
@[simp] theorem mem_originalSet {f : U → V} {S : Finset V} {u : U} :
    u ∈ originalSet f S ↔ f u ∈ S := by simp [originalSet]

structure Trace (c : C) where
  vertex : U → V
  used : Finset B
  name : ↥used ↪ E
  keep : ∀ e, name e ∈ T.A ∧ G.Joins (name e) (vertex (H.a e)) (vertex (H.b e))
  internal : ∀ e ∉ used, ∀ i, vertex (H.a e) ∈ (T.layer T.A T.D).B i ↔
    vertex (H.b e) ∈ (T.layer T.A T.D).B i
  omitted : ∀ e ∉ used, vertex (H.a e) ∉ (P.X ∪ P.W) \ T.pad ∧
    vertex (H.b e) ∉ (P.X ∪ P.W) \ T.pad
  exterior : ∀ x ∈ (P.X ∪ P.W) \ T.pad, T.tag x = c → ∃! u, vertex u = x
  body : ∀ i, (∀ x ∈ (T.layer T.A T.D).B i, T.tag x = c) →
    (originalSet vertex ((T.layer T.A T.D).B i)).card = T.size i

namespace Trace

variable {T H} {c : C} (Z : T.Trace H c)

def expand (I : Finset J) (X : Finset V) :=
  originalSet Z.vertex ((T.layer T.A T.D).reps I ∪ X)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem crossing [Fintype E] {S : Finset V} {e : E} :
    e ∈ G.boundary S ↔ ¬ (G.a e ∈ S ↔ G.b e ∈ S) := by
  simp [Graph.boundary]

variable [Fintype B] [Fintype E]

omit [DecidableEq U] [Fintype E] [DecidableEq E] in
theorem used_boundary (I : Finset J) {X : Finset V} (out : X ⊆ (P.X ∪ P.W) \ T.pad) :
    H.boundary (Z.expand I X) ⊆ Z.used := by
  intro e he
  by_contra absent
  obtain ⟨a,b⟩ := Z.omitted e absent
  apply crossing.mp he
  have xa : Z.vertex (H.a e) ∉ X := fun h => a (out h)
  have xb : Z.vertex (H.b e) ∉ X := fun h => b (out h)
  simp only [expand,mem_originalSet,mem_union,xa,xb,or_false,reps,mem_biUnion]
  exact exists_congr fun i => and_congr_right fun _ => Z.internal e absent i

omit [DecidableEq U] in
theorem cut_le (I : Finset J) {X : Finset V} (out : X ⊆ (P.X ∪ P.W) \ T.pad) :
    ((H.boundary (Z.expand I X)).card:ℝ) ≤
      cut G T.A ((T.layer T.A T.D).reps I ∪ X) := by
  have toCut (e : B) (he : e ∈ H.boundary (Z.expand I X)) :
      Z.name ⟨e,Z.used_boundary I out he⟩ ∈ G.boundary ((T.layer T.A T.D).reps I ∪ X) ∩ T.A := by
    obtain ⟨ha,hb⟩ := Z.keep ⟨e,Z.used_boundary I out he⟩
    refine mem_inter.mpr ⟨crossing.mpr ?_,ha⟩
    have old := crossing.mp he
    simp only [expand,mem_originalSet] at old
    rcases hb with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b]
      exact old
    · rw [a,b]
      exact fun h => old h.symm
  apply Nat.cast_le.mpr
  refine card_le_card_of_injective (f := fun e => ⟨Z.name ⟨e.val,Z.used_boundary I out e.property⟩,
    toCut e.val e.property⟩) ?_
  intro e f eq
  apply Subtype.ext
  exact congrArg (fun r : ↥Z.used => r.val) (Z.name.injective (congrArg Subtype.val eq))

end Trace

end
end MultiTotal.Division.Frame

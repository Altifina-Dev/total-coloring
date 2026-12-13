import TotalColoring.Slots

/-!
# Row sizes and assembly from assigned slots

When the uncolored edges are exactly the disjoint retained graphs, the
number of colored edges at a core vertex is its ambient degree minus its
retained degree. Properness makes their colors distinct. This gives the
row hypothesis without assuming a degree identity for the lists.
-/

namespace TotalColoring

open SimpleGraph Finset Overfull Conformability
open scoped Classical

private noncomputable def incident {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Finset G.edgeSet :=
  univ.filter fun e => v ∈ e.val

private theorem mem_incident {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {e : G.edgeSet} : e ∈ incident G v ↔ v ∈ e.val := by
  simp [incident]

private theorem incident_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (incident G v).card = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree]
  apply card_bij (fun e _ => e.val)
  · exact fun e h => G.mem_incidenceFinset.mpr ⟨e.property, (mem_filter.mp h).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro e he
    obtain ⟨edge, hv⟩ := G.mem_incidenceFinset.mp he
    exact ⟨⟨e, edge⟩, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩

namespace AssignedCore

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {P : PartialTotalColoring G (Fin (d + 2))} (C : AssignedCore P)

/-- Every colored incident edge is counted exactly once in the boundary palette. -/
private theorem colored_card [Fintype V] [DecidableRel G.Adj] (x : Fin C.n) :
    ((incident G (C.inclusion x)).filter fun e => ¬P.edge e = none).card =
      (C.boundaryColors x).card := by
  let color (e : G.edgeSet) := (P.edge e).getD 0
  have eq (e : G.edgeSet) (h : ¬P.edge e = none) : P.edge e = some (color e) := by
    cases he : P.edge e with
    | none => exact (h he).elim
    | some c => simp [color, he]
  apply card_bij (fun e _ => color e)
  · intro e he
    obtain ⟨inc, colored⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _, e, (mem_filter.mp inc).2, eq e colored⟩
  · intro e he f hf same
    obtain ⟨ie, ce⟩ := mem_filter.mp he
    obtain ⟨if', cf⟩ := mem_filter.mp hf
    exact P.proper e f _ _ (mem_filter.mp ie).2 (mem_filter.mp if').2
      (eq e ce) ((eq f cf).trans (congrArg some same.symm))
  · intro c hc
    obtain ⟨e, he, col⟩ := (mem_filter.mp hc).2
    exact ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he⟩, by simp [col]⟩,
      by simp [color, col]⟩

/-- At each core vertex, the uncolored edges are exactly the images of
the retained edges at that vertex. -/
def ExactAt : Prop :=
  ∀ x e, C.inclusion x ∈ (e : G.edgeSet).val →
    (P.edge e = none ↔ ∃ a : C.H.edgeSet, C.inclusion.toLineGraphEmbedding a = e)

theorem boundary_degree [Fintype V] [DecidableRel G.Adj] (exactAt : C.ExactAt)
    (x : Fin C.n) :
    let _ := C.adj
    C.H.degree x + (C.boundaryColors x).card = G.degree (C.inclusion x) := by
  let _ := C.adj
  have count : (incident C.H x).card =
      ((incident G (C.inclusion x)).filter fun e => P.edge e = none).card := by
    apply card_bij (fun a _ => C.inclusion.toLineGraphEmbedding a)
    · intro a ha
      have inc : C.inclusion x ∈ (C.inclusion.toLineGraphEmbedding a).val :=
        Sym2.mem_map.mpr ⟨x, mem_incident.mp ha, rfl⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, inc⟩,
        (exactAt x _ inc).mpr ⟨a, rfl⟩⟩
    · exact fun _ _ _ _ h => C.inclusion.toLineGraphEmbedding.injective h
    · intro e he
      obtain ⟨ie, empty⟩ := mem_filter.mp he
      have inc := (mem_filter.mp ie).2
      obtain ⟨a, rfl⟩ := (exactAt x e inc).mp empty
      obtain ⟨y, hy, same⟩ : ∃ y ∈ a.val, C.inclusion y = C.inclusion x := Sym2.mem_map.mp inc
      obtain rfl := C.inclusion.injective same
      exact ⟨a, mem_incident.mpr hy, rfl⟩
  have all := card_filter_add_card_filter_not (s := incident G (C.inclusion x))
    (fun e => P.edge e = none)
  rw [← count, C.colored_card, incident_card, incident_card] at all
  exact all

theorem row_size [Fintype V] [DecidableRel G.Adj] (reg : G.IsRegularOfDegree d)
    (exactAt : C.ExactAt) (x : Fin C.n) :
    let _ := C.adj
    (C.lists x).card = C.H.degree x := by
  have degree := C.boundary_degree exactAt x
  rw [reg] at degree
  exact Nat.add_right_cancel ((C.row_identity x).trans degree.symm)

/-- Local inputs to the two palette applications, expressed in terms of
boundary counts and assignments of slots instead of completed lists. -/
inductive Estimates (a : CoreAllowances) (L : ℝ) (J : ℕ) : Prop
  | tight (σ : ℝ) (nonneg : 0 ≤ σ) (small : 101 * σ ≤ a.μ)
      (lower : (1 - 100 * σ) * d ≤ (C.shape.size : ℝ))
      (upper : (C.shape.size : ℝ) ≤ (1 + 100 * σ) * d)
      (degree : let _ := C.adj
                ∀ x, (1 - a.μ) * d ≤ (C.H.degree x : ℝ))
      (counts : C.SlotCounts (101 * σ * d) (σ * d))
  | large (t : LargeCoreType) (typeBound : t.j ≤ J) (α : ℝ) (small : α ≤ a.η t.j)
      (lower : d ≤ C.shape.size)
      (degree : let _ := C.adj
                ∀ x, (1 - α) * d ≤ (C.H.degree x : ℝ))
      (walks : let _ := C.adj
               ∀ u v, C.shape.admissible u v →
                 (C.shape.size : ℝ) ^ (t.length - 1) / t.j ≤
                   ((C.H.finsetWalkLength t.length u v).card : ℝ))
      (counts : C.SlotCounts (2 * a.η t.j * d + CoreAllowances.error L t.j)
        (2 * a.η t.j * d + CoreAllowances.error L t.j))

theorem bounds [Fintype V] [DecidableRel G.Adj] (reg : G.IsRegularOfDegree d)
    (exactAt : C.ExactAt) (fits : C.shape.fits C.H)
    {a : CoreAllowances} {L : ℝ} {J : ℕ} (h : C.Estimates a L J) :
    C.retained.Bounds a L J := by
  refine ⟨fits, fun x => C.row_size reg exactAt x, ?_⟩
  cases h with
  | tight σ nonneg small lower upper degree counts =>
    exact .tight σ nonneg small lower upper degree (C.core_supports counts)
  | large t cap α small lower degree walks counts =>
    exact .large t cap α small lower degree walks (C.core_supports counts)

end AssignedCore

/-- Global data before constructing the lists. No coloring of a retained
edge is supplied. The equivalence specifies precisely which edges are blank. -/
structure SlotBoundary {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (a : CoreAllowances) (L : ℝ) (J : ℕ) where
  boundary : PartialTotalColoring G (Fin (d + 2))
  I : Type
  core : I → AssignedCore boundary
  disjoint : ∀ i j x y, (core i).inclusion x = (core j).inclusion y → i = j
  blank : ∀ e, boundary.edge e = none ↔ ∃ i x, (core i).inclusion.toLineGraphEmbedding x = e
  fits : ∀ i, (core i).shape.fits (core i).H
  estimates : ∀ i, (core i).Estimates a L J

namespace SlotBoundary

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {a : CoreAllowances} {L : ℝ} {J : ℕ} (B : SlotBoundary G d a L J)

theorem exactAt (i : B.I) : (B.core i).ExactAt := by
  intro x e inc
  rw [B.blank]
  constructor
  · rintro ⟨j, f, rfl⟩
    obtain ⟨y, _, same⟩ : ∃ y ∈ f.val, (B.core j).inclusion y = (B.core i).inclusion x :=
      Sym2.mem_map.mp inc
    obtain rfl := B.disjoint j i y x same
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨i, f, rfl⟩

/-- Construct the boundary data used by the final assembly theorem. -/
noncomputable def toBoundaryData [Fintype V] [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) : BoundaryData G d a L J where
  boundary := B.boundary
  I := B.I
  core i := (B.core i).retained
  disjoint := B.disjoint
  cover e := (B.blank e).mp
  free i := (B.core i).free
  bounds i := (B.core i).bounds reg (B.exactAt i) (B.fits i) (B.estimates i)

end SlotBoundary

end TotalColoring

import Conformability.Statements
import Conformability.CompleteCoreColorings
import Conformability.Walks
import Overfull.PaletteTheorem

/-!
# Completing the retained graphs

The final assembly in v66 uses one palette theorem for both ordinary and
bipartite cores. Its constants depend only on the walk parameters, so cores
of the same type share the constants independently of the size of the host.
A partial total coloring already assigns every vertex and every edge outside
the retained graphs. The conclusion preserves all these assignments.
-/

namespace TotalColoring

open SimpleGraph Overfull Conformability

/-- Walk parameters chosen before the graph in the prescribed-palette theorem. -/
structure CoreScale where
  b : ℝ
  length : ℕ
  positive : 0 < b
  odd : Odd length
  long : 3 ≤ length

namespace CoreScale

variable (r : CoreScale)

/-- The tolerance and minimum order are chosen together from the same theorem. -/
noncomputable def tolerance : ℝ :=
  (prescribed_palette_theorem r.b r.positive r.length r.odd r.long).choose

theorem tolerance_pos : 0 < r.tolerance :=
  (prescribed_palette_theorem r.b r.positive r.length r.odd r.long).choose_spec.1

noncomputable def minOrder : ℕ :=
  (prescribed_palette_theorem r.b r.positive r.length r.odd r.long).choose_spec.2.choose

theorem minOrder_pos : 0 < r.minOrder :=
  (prescribed_palette_theorem r.b r.positive r.length r.odd r.long).choose_spec.2.choose_spec.1

theorem realize {n q : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (s : CoreShape (Fin n)) (P : Fin n → Finset (Fin q))
    (h : CompletionHypotheses r.b r.tolerance r.length r.minOrder q H s P) :
    ∃ f : H.lineGraph.Coloring (Fin q), Realizes H (fun x => (P x : Set (Fin q))) f :=
  (prescribed_palette_theorem r.b r.positive r.length r.odd r.long).choose_spec.2.choose_spec.2
    n q H s P h

noncomputable def tight : CoreScale :=
  ⟨1 / 2, 3, by norm_num, by decide, le_rfl⟩

end CoreScale

/-- The first step and a common neighbor give at least half the square of
the larger part size in three-walks. The ordinary case includes equal ends. -/
theorem tight_core_walks {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (s : CoreShape V) (fits : s.fits H)
    (dense : ∀ x, 9 * s.size ≤ 10 * H.degree x)
    (u v : V) (pair : s.admissible u v) :
    (1 / 2 : ℝ) * (s.size : ℝ) ^ 2 ≤ ((H.finsetWalkLength 3 u v).card : ℝ) := by
  have count : H.minDegree * (2 * H.minDegree - s.size) ≤
      (H.finsetWalkLength 3 u v).card := by
    cases s with
    | ordinary => exact three_walks_lower_bound H u v
    | bipartite A B =>
      have bip : H.IsBipartiteWith (A : Set V) (B : Set V) :=
        ⟨Set.disjoint_left.mpr fun _ x y => Finset.disjoint_left.mp fits.1 x y,
          fun {x y} h => fits.2.2 x y h⟩
      exact bipartite_three_walks_lower_bound H A B bip pair.1 pair.2
  let _ : Nonempty V := ⟨u⟩
  obtain ⟨w, hw⟩ := H.exists_minimal_degree_vertex
  have deg := dense w
  rw [← hw] at deg
  have common : 4 * s.size ≤ 5 * (2 * H.minDegree - s.size) := by omega
  have product := Nat.mul_le_mul deg common
  have twice : s.size ^ 2 ≤ 2 * (H.finsetWalkLength 3 u v).card := by
    nlinarith only [product, count, Nat.zero_le (s.size ^ 2)]
  have cast : (s.size : ℝ) ^ 2 ≤ 2 * ((H.finsetWalkLength 3 u v).card : ℝ) := by
    exact_mod_cast twice
  linarith

/-- Each retained graph is labeled independently and embedded as a subgraph.
In particular, edges within one shore of a bipartite core can be boundary edges. -/
structure RetainedCore {V : Type*} (G : SimpleGraph V) (q : ℕ) where
  n : ℕ
  H : SimpleGraph (Fin n)
  adj : DecidableRel H.Adj
  inclusion : H.Copy G
  shape : CoreShape (Fin n)
  lists : Fin n → Finset (Fin q)

namespace RetainedCore

variable {V : Type*} {G : SimpleGraph V} {q : ℕ} (C : RetainedCore G q)

/-- This condition requires walk counts, degrees, missing-color bounds and
support parity or balance, all on the uncolored graph itself. -/
def Ready : Prop :=
  letI := C.adj
  ∃ r : CoreScale,
    CompletionHypotheses r.b r.tolerance r.length r.minOrder q C.H C.shape C.lists

theorem realize (h : C.Ready) :
    ∃ f : C.H.lineGraph.Coloring (Fin q),
      Realizes C.H (fun x => (C.lists x : Set (Fin q))) f := by
  let _ := C.adj
  obtain ⟨r, hr⟩ := h
  exact r.realize C.H C.shape C.lists hr

/-- In a tight core the degree bound supplies the required walks. -/
theorem ready_of_tight (positive : 0 < q) (fits : C.shape.fits C.H)
    (large : CoreScale.tight.minOrder ≤ C.shape.size)
    (dense : let _ := C.adj
             ∀ x, 9 * C.shape.size ≤ 10 * C.H.degree x)
    (sizes : let _ := C.adj
             ∀ x, (C.lists x).card = C.H.degree x)
    (rows : ∀ x, (q - (C.lists x).card : ℕ) ≤ CoreScale.tight.tolerance * C.shape.size)
    (columns : C.shape.columnConditions C.lists CoreScale.tight.tolerance) :
    C.Ready := by
  let _ := C.adj
  exact ⟨CoreScale.tight, positive, fits, large, tight_core_walks C.H C.shape fits dense,
    sizes, rows, columns⟩

end RetainedCore

/-- Inputs at the last step of the assembly. All vertex colors are fixed.
The lists omit these colors and every incident color already in use.
Only uncovered edges need to be accounted for by the retained graphs. -/
structure CoreAssembly {V : Type*} (G : SimpleGraph V) (d : ℕ) where
  boundary : PartialTotalColoring G (Fin (d + 2))
  I : Type
  core : I → RetainedCore G (d + 2)
  disjoint : ∀ i j x y, (core i).inclusion x = (core j).inclusion y → i = j
  cover : ∀ e, boundary.edge e = none → ∃ i a, (core i).inclusion.toLineGraphEmbedding a = e
  free : ∀ i x c, c ∈ (core i).lists x → boundary.Free ((core i).inclusion x) c
  ready : ∀ i, (core i).Ready

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}

/-- The retained edges can be colored simultaneously without changing any
vertex or previously colored edge, with no bound on the number of cores. -/
theorem CoreAssembly.complete (A : CoreAssembly G d) :
    ∃ Q : Conformability.TotalColoring G (d + 2), Q.vertex = A.boundary.vertex ∧
      ∀ e c, A.boundary.edge e = some c → Q.edge e = c := by
  exact A.boundary.complete_from_cores (fun i => (A.core i).H) (fun i => (A.core i).inclusion)
    (fun i x => ((A.core i).lists x : Set (Fin (d + 2)))) A.free A.disjoint A.cover
    (fun i => (A.core i).realize (A.ready i))

theorem totalColoring_of_cores (A : CoreAssembly G d) :
    Nonempty (Conformability.TotalColoring G (d + 2)) := by
  obtain ⟨Q, _⟩ := A.complete
  exact ⟨Q⟩

end TotalColoring

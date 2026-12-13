import TotalColoring.ExtractionScales

/-!
# Projecting the trimmed cells to the original graph

Represent a core by the union of the plus vertices of one cell and those
of its partner. A fixed cell produces an ordinary core. A pair of different
cells produces two disjoint parts, and the same union is obtained in either
order. Taking the image of the family of cells keeps a single copy of each
union.
-/

namespace TotalColoring.Extraction

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} {d t : ℕ} {L r : ℝ} {σ : ℕ → ℝ}

/-- The survivors of a cell. -/
def kept (X D : Finset V) := X \ D

theorem mem_kept {x : V} {X D : Finset V} : x ∈ kept X D ↔ x ∈ X ∧ x ∉ D := mem_sdiff

theorem Clean.survivors {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V ≃ V} {P : Finset (Finset V)} {p : Finset V → Finset V} {D : Finset V}
    {m b : ℝ} (h : Clean G f P p D d m b) {X : Finset V} (hx : X ∈ P) :
    mirror f (kept X D) = kept (p X) D ∧
    (∀ x ∈ kept X D, m ≤ degreeTo G (kept X D) x) ∧ RobustCut G d b (kept X D) :=
  ⟨h.reflects X hx, h.lower X hx, h.robust X hx⟩

variable [Fintype V]

def plus (Y : Finset (V ⊕ V)) : Finset V := univ.filter fun v => Sum.inl v ∈ Y
def minus (Y : Finset (V ⊕ V)) : Finset V := univ.filter fun v => Sum.inr v ∈ Y

theorem mem_plus {Y : Finset (V ⊕ V)} {x : V} : x ∈ plus Y ↔ Sum.inl x ∈ Y := by simp [plus]
theorem mem_minus {Y : Finset (V ⊕ V)} {x : V} : x ∈ minus Y ↔ Sum.inr x ∈ Y := by simp [minus]

theorem plus_mirror (Y : Finset (V ⊕ V)) :
    plus (mirror (Equiv.sumComm V V) Y) = minus Y := by
  have inv : Function.Involutive (Equiv.sumComm V V) := by rintro (x | x) <;> rfl
  ext x
  rw [mem_plus, mem_mirror _ inv, mem_minus]
  rfl

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem degreeTo_minus (Y : Finset (V ⊕ V)) (x : V) :
    degreeTo G (minus Y) x = degreeTo G.bipartiteDoubleCover Y (.inl x) := by
  have eq : ((minus Y).filter (G.Adj x)).map (.inr : V ↪ V ⊕ V) =
      Y.filter (G.bipartiteDoubleCover.Adj (.inl x)) := by
    ext y
    rw [mem_filter]
    cases y <;> simp [mem_minus, bipartiteDoubleCover]
  unfold degreeTo
  rw [← eq, card_map]

namespace CleanCover

variable (C : CleanCover G d L r σ t) {X Y : Finset (V ⊕ V)}

def part (X : Finset (V ⊕ V)) := plus (kept X C.D)

def core (X : Finset (V ⊕ V)) := C.part X ∪ C.part (C.p X)

def cores := C.P.image C.core

theorem mem_part {v : V} : v ∈ C.part X ↔ Sum.inl v ∈ X ∧ Sum.inl v ∉ C.D := by
  rw [part, mem_plus, mem_kept]

theorem opposite (hx : X ∈ C.P) : C.part (C.p X) = minus (kept X C.D) := by
  rw [part, ← (C.clean.survivors hx).1, plus_mirror]

theorem disjoint (hx : X ∈ C.P) (hy : Y ∈ C.P) (neq : X ≠ Y) :
    Disjoint (C.part X) (C.part Y) := by
  refine disjoint_left.mpr fun x h1 h2 => ?_
  exact disjoint_left.mp (C.cells.disjoint hx hy neq) (C.mem_part.mp h1).1 (C.mem_part.mp h2).1

/-- This measures internal degree for an ordinary core, and degree across
the two parts for a bipartite core. -/
theorem retained (hx : X ∈ C.P) {x : V} (hv : x ∈ C.part X) :
    (1 - errorAt L r σ t) * d ≤ degreeTo G (C.part (C.p X)) x := by
  rw [C.opposite hx, degreeTo_minus]
  exact (C.clean.survivors hx).2.1 _ (mem_plus.mp hv)

theorem part_nonempty (hd : 0 < d) (small : errorAt L r σ t ≤ 1 / 10) (hx : X ∈ C.P) :
    (C.part X).Nonempty := by
  obtain ⟨x, hin, hout⟩ := C.nonempty X hx
  cases x with
  | inl v => exact ⟨v, C.mem_part.mpr ⟨hin, hout⟩⟩
  | inr v =>
    have hv : v ∈ C.part (C.p X) := by
      rw [C.opposite hx, mem_minus, mem_kept]
      exact ⟨hin, hout⟩
    have low := C.retained (C.partners.mem X hx) hv
    rw [C.partners.involutive X hx] at low
    have pos : 0 < (1 - errorAt L r σ t) * d :=
      mul_pos (by linarith) (by exact_mod_cast hd)
    have bound := pos.trans_le (low.trans (degreeTo_le_card G _ v))
    rw [← card_pos]
    exact_mod_cast bound

theorem part_size (hd : 0 < d) (small : errorAt L r σ t ≤ 1 / 10) (hx : X ∈ C.P) :
    (1 - errorAt L r σ t) * d ≤ (C.part X).card := by
  obtain ⟨x, hv⟩ := C.part_nonempty hd small (C.partners.mem X hx)
  have low := C.retained (C.partners.mem X hx) hv
  rw [C.partners.involutive X hx] at low
  exact low.trans (degreeTo_le_card G _ x)

theorem core_partner (hx : X ∈ C.P) : C.core (C.p X) = C.core X := by
  simp only [core, C.partners.involutive X hx, union_comm]

theorem core_form (hx : X ∈ C.P) :
    (C.p X = X ∧ C.core X = C.part X) ∨
    (C.p X ≠ X ∧ Disjoint (C.part X) (C.part (C.p X))) := by
  by_cases eq : C.p X = X
  · exact Or.inl ⟨eq, by simp [core, eq]⟩
  · exact Or.inr ⟨eq, C.disjoint hx (C.partners.mem X hx) (Ne.symm eq)⟩

theorem core_rep {x : V} {U : Finset V} (hu : U ∈ C.cores) (hx : x ∈ U) :
    ∃ Z ∈ C.P, x ∈ C.part Z ∧ C.core Z = U := by
  obtain ⟨Y, hy, rfl⟩ := mem_image.mp hu
  rcases mem_union.mp hx with first | second
  · exact ⟨Y, hy, first, rfl⟩
  · exact ⟨C.p Y, C.partners.mem _ hy, second, C.core_partner hy⟩

theorem cores_disjoint : (C.cores : Set (Finset V)).PairwiseDisjoint id := by
  intro U hu W hw neq
  refine disjoint_left.mpr fun x h1 h2 => ?_
  obtain ⟨A, ha, ax, rfl⟩ := C.core_rep hu h1
  obtain ⟨B, hb, bx, rfl⟩ := C.core_rep hw h2
  exact disjoint_left.mp (C.disjoint ha hb (fun e => neq (congrArg C.core e))) ax bx

/-- At most one base vertex can be missed per deleted plus copy. -/
theorem missed : ((univ \ C.cores.biUnion id).card : ℝ) ≤ lossAt L σ t * d := by
  have sub : (univ \ C.cores.biUnion id).map (.inl : V ↪ V ⊕ V) ⊆ C.D := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
    obtain ⟨Y, hy, hin⟩ := C.cells.cover (.inl v)
    by_contra good
    have inc : v ∈ C.part Y := C.mem_part.mpr ⟨hin, good⟩
    exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr
      ⟨C.core Y, mem_image.mpr ⟨Y, hy, rfl⟩, mem_union_left _ inc⟩)
  have count := card_le_card sub
  rw [card_map] at count
  exact le_trans (by exact_mod_cast count) C.deleted

/-- Count a bipartite core's retained edges from both parts. -/
theorem part_difference (hd : 0 < d) (cap : ∀ x, G.degree x ≤ d)
    (order : (Fintype.card V : ℝ) ≤ L * d) (err : 0 ≤ errorAt L r σ t) (hx : X ∈ C.P) :
    (C.part X).card - ((C.part (C.p X)).card : ℝ) ≤ L * errorAt L r σ t * d := by
  have edges : (C.part X).card * ((1 - errorAt L r σ t) * d) ≤
      (C.part (C.p X)).card * (d : ℝ) := by
    calc
      _ = ∑ _x ∈ C.part X, (1 - errorAt L r σ t) * d := by simp
      _ ≤ cross G (C.part X) (C.part (C.p X)) := sum_le_sum fun _ hv => C.retained hx hv
      _ = cross G (C.part (C.p X)) (C.part X) := cross_comm G _ _
      _ ≤ _ := cross_le_degree G cap _ _
  have top : ((C.part X).card : ℝ) ≤ L * d := le_trans (by exact_mod_cast card_le_univ _) order
  apply le_of_mul_le_mul_right _ (show 0 < (d : ℝ) by positivity)
  linarith only [edges, mul_le_mul_of_nonneg_right top
    (show 0 ≤ errorAt L r σ t * d by positivity)]

theorem imbalance (hd : 0 < d) (cap : ∀ x, G.degree x ≤ d)
    (order : (Fintype.card V : ℝ) ≤ L * d) (err : 0 ≤ errorAt L r σ t) (hx : X ∈ C.P) :
    |((C.part X).card : ℝ) - (C.part (C.p X)).card| ≤ L * errorAt L r σ t * d := by
  have rev := C.part_difference hd cap order err (C.partners.mem X hx)
  rw [C.partners.involutive X hx] at rev
  rw [abs_le]
  exact ⟨by linarith only [rev], C.part_difference hd cap order err hx⟩

theorem covered : (Fintype.card V : ℝ) ≤ (C.cores.biUnion id).card + lossAt L σ t * d := by
  have eq : ((univ \ C.cores.biUnion id).card : ℝ) + (C.cores.biUnion id).card =
      Fintype.card V := by
    have e : (univ \ C.cores.biUnion id).card + (C.cores.biUnion id).card =
        Fintype.card V := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
      exact Nat.sub_add_cancel (card_le_univ _)
    exact_mod_cast e
  linarith only [eq, C.missed]

theorem covered_card_sum :
    (Fintype.card V : ℝ) ≤ ((∑ U ∈ C.cores, U.card : ℕ) : ℝ) + lossAt L σ t * d := by
  have hc := C.covered
  rw [card_biUnion C.cores_disjoint] at hc
  exact hc

end CleanCover

/-- The two deletion stages together miss at most the allowed number
of vertices of the input graph. The selected sets use the surviving
vertex subtype, included in the original graph by `Subtype.val`. -/
theorem projection_coverage {S : Finset V} (trim : Trimmed G d L r S)
    (C : CleanCover (G.induce (S : Set V)) d L r σ t) (hl : 1 ≤ L) (hr : 0 < r) :
    (Fintype.card V : ℝ) ≤ ((∑ U ∈ C.cores, U.card : ℕ) : ℝ) + errorAt L r σ t * d := by
  have count := C.covered_card_sum
  have cc : Fintype.card (S : Set V) = S.card := by simp
  rw [cc] at count
  unfold errorAt
  have pos : 0 ≤ L := by linarith
  linarith only [trim.loss, count, show 0 ≤ L * r * d by positivity]

end

end TotalColoring.Extraction

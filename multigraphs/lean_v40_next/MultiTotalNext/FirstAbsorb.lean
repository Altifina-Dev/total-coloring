import MultiTotalNext.FirstLinks

/-!
# Simultaneous absorption in Section 6.2

An index names a part, with a fixed point of the involution for an ordinary
core. Tests always use the original parts. A successful vertex is assigned
to the part opposite the tested one. The available vertices exclude the first
family and the cores already chosen. Only tight and small parts are tested.
-/

namespace MultiTotal

open Finset TotalColoring.Extraction
open scoped Classical
noncomputable section

structure Absorption (V I : Type) where
  part : I → Finset V
  paired : I → I
  back : Function.Involutive paired
  separate : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  available : Finset V
  away : ∀ i, Disjoint available (part i)
  tested : I → Prop
  tight : I → Prop
  threshold : I → ℝ
  small : ∀ i, tested i → threshold i < 1 / 4

namespace Absorption

variable {V E I : Type} [Fintype E] (P : Absorption V I)
    (G : Graph V E) [DecidableRel G.underlying.Adj] (d : ℕ)

def score (i : I) (x : V) : ℝ :=
  if P.tight i then degreeTo G.underlying (P.part i) x else G.edgeTo (P.part i) x

def qualifies (i : I) (x : V) : Prop :=
  P.tested i ∧ (1 - 2 * P.threshold i) * d ≤ P.score G i x

def added (i : I) : Finset V := P.available.filter (P.qualifies G d (P.paired i))

def enlarged (i : I) : Finset V := P.part i ∪ P.added G d i

def exterior : Finset V := P.available.filter fun x => ∀ i, ¬ P.qualifies G d i x

def retained (i : I) : Finset E := G.across (P.enlarged G d i) (P.enlarged G d (P.paired i))

theorem score_le (i : I) (x : V) : P.score G i x ≤ G.edgeTo (P.part i) x := by
  unfold score
  split
  · exact G.degreeTo_le_edges _ _
  · exact le_rfl

theorem old_sub (i : I) : P.part i ⊆ P.enlarged G d i := subset_union_left

theorem added_sub (i : I) : P.added G d i ⊆ P.available := filter_subset _ _

theorem old_added (i j : I) : Disjoint (P.part i) (P.added G d j) :=
  (P.away i).symm.mono_right (P.added_sub G d j)

theorem assignment (i : I) (x : V) :
    x ∈ P.added G d (P.paired i) ↔ x ∈ P.available ∧ P.qualifies G d i x := by
  rw [added, P.back, mem_filter]

theorem partition (x : V) :
    x ∈ P.available ↔ x ∈ P.exterior G d ∨ ∃ i, x ∈ P.added G d i := by
  constructor
  · intro hx
    by_cases h : ∀ i, ¬ P.qualifies G d i x
    · exact Or.inl (mem_filter.mpr ⟨hx, h⟩)
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Or.inr ⟨P.paired i, (P.assignment G d i x).mpr ⟨hx, hi⟩⟩
  · rintro (h | ⟨i, hi⟩)
    · exact (mem_filter.mp h).1
    · exact P.added_sub G d i hi

theorem exterior_away (i : I) : Disjoint (P.exterior G d) (P.enlarged G d i) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨av, none⟩ := mem_filter.mp hx
  rcases mem_union.mp hy with old | new
  · exact disjoint_left.mp (P.away i) av old
  · exact none _ (mem_filter.mp new).2

variable {d} {G}

theorem dominant (hd : 0 < d) {i : I} {x : V} (h : P.qualifies G d i x) :
    (d : ℝ) / 2 < G.edgeTo (P.part i) x := by
  apply lt_of_lt_of_le _ (h.2.trans (P.score_le G i x))
  linarith only [mul_lt_mul_of_pos_right (P.small i h.1) (show (0 : ℝ) < d by positivity)]

/-- Both old and new vertices send enough edges to the original opposite part.
In particular, no losses from new intermediate vertices enter the walk count. -/
theorem degree_original {i : I} {α : ℝ}
    (initial : ∀ x ∈ P.part i, (1 - α) * d ≤ G.edgeTo (P.part (P.paired i)) x)
    (scale : P.tested (P.paired i) → 2 * P.threshold (P.paired i) ≤ α)
    (x : V) (hx : x ∈ P.enlarged G d i) :
    (1 - α) * d ≤ G.edgeTo (P.part (P.paired i)) x := by
  rcases mem_union.mp hx with old | new
  · exact initial x old
  · have hit : P.qualifies G d (P.paired i) x := (mem_filter.mp new).2
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (scale hit.1) 1) (Nat.cast_nonneg d)).trans
      (hit.2.trans (P.score_le G _ x))

variable [Fintype V]

theorem unique (hG : G.delta ≤ d) (hd : 0 < d) {i j : I} {x : V}
    (hi : P.qualifies G d i x) (hj : P.qualifies G d j x) : i = j := by
  by_contra ne
  linarith only [P.dominant hd hi, P.dominant hd hj, G.edgeTo_partition hG (P.separate i j ne) x]

theorem enlarged_disjoint (hG : G.delta ≤ d) (hd : 0 < d) (i j : I) (ne : i ≠ j) :
    Disjoint (P.enlarged G d i) (P.enlarged G d j) := by
  refine disjoint_left.mpr fun x hi hj => ?_
  rcases mem_union.mp hi with a | b <;> rcases mem_union.mp hj with c | e
  · exact disjoint_left.mp (P.separate i j ne) a c
  · exact disjoint_left.mp (P.old_added G d i j) a e
  · exact disjoint_left.mp (P.old_added G d j i) c b
  · exact ne (P.back.injective (P.unique hG hd (mem_filter.mp b).2 (mem_filter.mp e).2))

theorem retained_degree (hG : G.delta ≤ d) (hd : 0 < d)
    {i : I} {x : V} (hx : x ∈ P.enlarged G d i) :
    G.edgeTo (P.enlarged G d (P.paired i)) x = ((G.star (P.retained G d i) x).card : ℝ) := by
  apply G.edgeTo_across _ hx
  by_cases eq : i = P.paired i
  · exact Or.inl (congrArg (P.enlarged G d) eq)
  · exact Or.inr (P.enlarged_disjoint hG hd _ _ eq)

theorem minimum_degree (hG : G.delta ≤ d) (hd : 0 < d) {i : I} {α : ℝ}
    (initial : ∀ x ∈ P.part i, (1 - α) * d ≤ G.edgeTo (P.part (P.paired i)) x)
    (scale : P.tested (P.paired i) → 2 * P.threshold (P.paired i) ≤ α)
    (x : V) (hx : x ∈ P.enlarged G d i) :
    (1 - α) * d ≤ ((G.star (P.retained G d i) x).card : ℝ) := by
  rw [← P.retained_degree hG hd hx]
  exact (P.degree_original initial scale x hx).trans (G.edgeTo_mono (P.old_sub G d _) x)

end Absorption

end
end MultiTotal

import MultiTotalNext.PadBuild
import MultiTotalNext.FirstAbsorb
import TotalColoring.ExtractionPacking

/-!
## Passing from simultaneous absorption to the host

Members of the first family remain ordinary cores. All the later
parts, including any absorbed vertices, keep the same involution.
The retained degrees use the actual edge names across the two sides.
-/

namespace MultiTotal.Absorption

open Finset TotalColoring.Host TotalColoring.Extraction
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [Fintype E] (P : Absorption V I)
    {G : Graph V E} [DecidableRel G.underlying.Adj] {d N : ℕ} {r α β : ℝ}
    {A : Finset (Finset V)}

omit [Fintype V] in
theorem host_away (d : ℕ) (G : Graph V E) [DecidableRel G.underlying.Adj]
    (old : ∀ S ∈ A, ∀ i, Disjoint S (P.part i))
    (avail : Disjoint (covered A) P.available) :
    ∀ S ∈ A, ∀ i, Disjoint S (P.enlarged G d i) := by
  intro S hs i
  refine disjoint_union_right.mpr ⟨old S hs i, ?_⟩
  exact avail.mono (fun x hx => mem_covered.mpr ⟨S, hs, hx⟩) (P.added_sub G d i)

omit [Fintype V] in
theorem host_exterior (d : ℕ) (G : Graph V E) [DecidableRel G.underlying.Adj]
    (avail : ∀ x, x ∈ P.available ↔ (∀ S ∈ A, x ∉ S) ∧ (∀ i, x ∉ P.part i)) :
    ∀ x, x ∈ P.exterior G d ↔ (∀ S ∈ A, x ∉ S) ∧ (∀ i, x ∉ P.enlarged G d i) := by
  intro x
  constructor
  · intro hx
    have mem : x ∈ P.available := (mem_filter.mp hx).1
    exact ⟨((avail x).mp mem).1,
      fun i => disjoint_left.mp (P.exterior_away G d i) hx⟩
  · rintro ⟨first, last⟩
    have mem := (avail x).mpr ⟨first, fun i h => last i (P.old_sub G d i h)⟩
    rcases (P.partition G d x).mp mem with he | ⟨i, hi⟩
    · exact he
    · exact (last i (mem_union_right _ hi)).elim

theorem host_available [Fintype I] {B : Finset (Finset V)}
    (av : P.available = (univ \ covered A) \ covered B)
    (parts : covered B = univ.biUnion P.part) :
    ∀ x, x ∈ P.available ↔ (∀ S ∈ A, x ∉ S) ∧ (∀ i, x ∉ P.part i) := by
  intro x
  simp [av, parts, mem_covered]

def hostParts (hG : G.delta ≤ d) (hd : 0 < d)
    (family : FirstFamily G.underlying d r α A)
    (away : ∀ S ∈ A, ∀ i, Disjoint S (P.enlarged G d i)) : Parts (↥A ⊕ I) V where
  part := Sum.elim Subtype.val (P.enlarged G d)
  opposite := Sum.map id P.paired
  inv := by
    rintro (s | i)
    · rfl
    · exact congrArg Sum.inr (P.back i)
  disjoint := by
    rintro (s | i) (t | j) ne
    · exact family.disjoint s.property t.property
        (fun eq => ne (congrArg Sum.inl (Subtype.ext eq)))
    · exact away s.val s.property j
    · exact (away t.val t.property i).symm
    · exact P.enlarged_disjoint hG hd i j (fun eq => ne (congrArg Sum.inr eq))

variable (hG : G.delta ≤ d) (hd : 0 < d)
    (family : FirstFamily G.underlying d r α A)
    (away : ∀ S ∈ A, ∀ i, Disjoint S (P.enlarged G d i))

theorem hostParts_first (s : ↥A) :
    G.retainedPart (P.hostParts hG hd family away) (.inl s) = G.inside s.val :=
  G.retained_ordinary _ _ rfl

theorem hostParts_later (i : I) :
    G.retainedPart (P.hostParts hG hd family away) (.inr i) = P.retained G d i := by
  ext e
  rw [Graph.retainedPart, mem_filter, retained, Graph.across, mem_filter]
  simp only [hostParts, Sum.elim_inr, Sum.map_inr]
  tauto

theorem hostParts_exterior
    (ext : ∀ x, x ∈ P.exterior G d ↔ (∀ S ∈ A, x ∉ S) ∧ (∀ i, x ∉ P.enlarged G d i))
    (x : V) : (P.hostParts hG hd family away).exterior x ↔ x ∈ P.exterior G d := by
  rw [ext]
  constructor
  · intro hx
    exact ⟨fun S hs => hx (.inl ⟨S, hs⟩), fun i => hx (.inr i)⟩
  · rintro ⟨a, b⟩ (s | i)
    · exact a s.val s.property
    · exact b i

theorem hostParts_bounds (hr : 100 * r ≤ 1) (ha : α ≤ 1 / 10000)
    (size : ∀ i, ((P.enlarged G d i).card : ℝ) ≤ ((N : ℝ) + 2) * d)
    (deg : ∀ i, ∀ x ∈ P.enlarged G d i,
      (1 - 1 / 10000) * (d : ℝ) ≤ G.edgeTo (P.enlarged G d (P.paired i)) x) :
    G.PadBounds (P.hostParts hG hd family away) N d := by
  constructor
  · rintro (s | i)
    · have h := (family.core s.val s.property).size
      have le : (s.val.card : ℝ) ≤ ((N : ℝ) + 2) * d := by
        linarith only [(abs_le.mp h).2,
          mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg d : (0 : ℝ) ≤ d),
          show (0 : ℝ) ≤ (N : ℝ) * d by positivity]
      exact_mod_cast le
    · change (P.enlarged G d i).card ≤ (N + 2) * d
      exact_mod_cast size i
  · rintro (s | i) x hx
    · rw [P.hostParts_first]
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left ha 1) (Nat.cast_nonneg d)).trans
        (((family.core s.val s.property).inside x hx).trans (G.distinct_inside_le hx))
    · rw [P.hostParts_later, ← P.retained_degree hG hd hx]
      exact deg i x hx

theorem hostParts_gap
    (ext : ∀ x, x ∈ P.exterior G d ↔ (∀ S ∈ A, x ∉ S) ∧ (∀ i, x ∉ P.enlarged G d i))
    (gap : ∀ T ⊆ P.exterior G d, T.card ≤ N * d →
      2 * ((G.inside T).card : ℝ) ≤ (1 - β) * d * T.card) :
    G.OutsideGap (P.hostParts hG hd family away) N d β := by
  intro U sm outside
  exact gap U (fun x hx => (P.hostParts_exterior hG hd family away ext x).mp (outside x hx)) sm

end
end MultiTotal.Absorption

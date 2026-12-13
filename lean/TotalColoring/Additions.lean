import TotalColoring.ExtractionCover

/-! Section 4, additions to tight parts. All tests are made on the
original parts. The packing is maximal before any additions. -/

namespace TotalColoring.Extraction

open Finset
open scoped Classical

noncomputable section

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K : ℕ} {μ w L r : ℝ} {σ : ℕ → ℝ} {A P : Finset (Finset V)}

/-- With μ₁ = μ/4, the contact test uses the threshold 1 - 2μ₁. -/
def additions (d : ℕ) (μ : ℝ) (outside S : Finset V) : Finset V :=
  outside.filter fun x => (1 - μ / 2) * d ≤ degreeTo G S x

variable [Fintype V]

theorem unique_contact (reg : G.IsRegularOfDegree d) (hd : 0 < d) (small : μ < 1)
    {Y S T : Finset V} (sep : Disjoint S T) :
    Disjoint (additions G d μ Y S) (additions G d μ Y T) := by
  apply disjoint_left.mpr
  intro x hx hy
  have pos : 0 < (1 - μ) * d := mul_pos (by linarith) (by exact_mod_cast hd)
  linarith only [pos, degreeTo_add_le G reg sep x, (mem_filter.mp hx).2, (mem_filter.mp hy).2]

theorem additions_bound (reg : G.IsRegularOfDegree d) (hd : 0 < d) (small : μ ≤ 1 / 4)
    {Y S T : Finset V} (away : Disjoint Y T)
    {s : ℝ} (pos : 0 ≤ s) (tiny : s ≤ 1 / 4)
    (part : (S.card : ℝ) ≤ (1 + s) * d)
    (retained : ∀ x ∈ S, (1 - s) * d ≤ degreeTo G T x) :
    ((additions G d μ Y S).card : ℝ) ≤ 2 * s * d := by
  let Z := additions G d μ Y S
  have sep := away.mono_left (show Z ⊆ Y from filter_subset _ _)
  have contacts : (Z.card : ℝ) * ((1 - μ / 2) * d) ≤ S.card * (s * d) := by
    calc
      _ = ∑ _x ∈ Z, (1 - μ / 2) * d := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Z, degreeTo G S x := sum_le_sum fun _ hx => (mem_filter.mp hx).2
      _ = ∑ x ∈ S, degreeTo G Z x := by rw [sum_degreeTo_comm]
      _ ≤ ∑ _x ∈ S, s * d := by
        apply sum_le_sum
        intro x hx
        linarith only [retained x hx, degreeTo_add_le G reg sep x]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have dp : 0 < (d : ℝ) := by exact_mod_cast hd
  change (Z.card : ℝ) ≤ _
  apply le_of_mul_le_mul_right _ dp
  linarith only [contacts, mul_le_mul_of_nonneg_right part (show 0 ≤ s * d by positivity),
    mul_le_mul_of_nonneg_right small (show 0 ≤ (Z.card : ℝ) * d by positivity),
    mul_le_mul_of_nonneg_right tiny (show 0 ≤ s * d ^ 2 by positivity),
    show (0 : ℝ) ≤ s * d ^ 2 by positivity]

/-- For each core, specify the original tight parts that attract new vertices. -/
def enlarged (d : ℕ) (μ : ℝ) (A P : Finset (Finset V))
    (parts : Finset V → Finset (Finset V)) (W : Finset V) : Finset V :=
  W ∪ (parts W).biUnion (additions G d μ (univ \ (covered A ∪ covered P)))

def exteriorSet (d : ℕ) (μ : ℝ) (A P : Finset (Finset V))
    (parts : Finset V → Finset (Finset V)) : Finset V :=
  univ \ (covered A ∪ P.biUnion (enlarged G d μ A P parts))

namespace TwoScales

variable (h : TwoScales G d μ w L r σ K A P)
    (parts : Finset V → Finset (Finset V))

include h

theorem enlarged_disjoint (reg : G.IsRegularOfDegree d) (hd : 0 < d) (small : μ < 1)
    (inside : ∀ W ∈ P, ∀ S ∈ parts W, S ⊆ W) :
    (P : Set (Finset V)).PairwiseDisjoint (enlarged G d μ A P parts) := by
  intro W hw T ht ne
  have sep : Disjoint W T := h.second.1.disjoint hw ht ne
  refine disjoint_left.mpr fun x hx hy => ?_
  rcases mem_union.mp hx with first | add
  · rcases mem_union.mp hy with second | add'
    · exact disjoint_left.mp sep first second
    obtain ⟨_, _, member⟩ := mem_biUnion.mp add'
    exact (mem_sdiff.mp (mem_filter.mp member).1).2
      (mem_union_right _ (mem_covered.mpr ⟨W, hw, first⟩))
  obtain ⟨S, hs, hit⟩ := mem_biUnion.mp add
  rcases mem_union.mp hy with second | add'
  · exact (mem_sdiff.mp (mem_filter.mp hit).1).2
      (mem_union_right _ (mem_covered.mpr ⟨T, ht, second⟩))
  obtain ⟨U, hu, hit'⟩ := mem_biUnion.mp add'
  have pair := sep.mono (inside W hw S hs) (inside T ht U hu)
  exact disjoint_left.mp (unique_contact G reg hd small pair) hit hit'

omit h in
theorem outside {U : Finset V} (sub : U ⊆ exteriorSet G d μ A P parts) :
    Disjoint U (covered A) ∧ Disjoint U (covered P) := by
  have out := fun x (hx : x ∈ U) => (mem_sdiff.mp (sub hx)).2
  constructor
  · exact disjoint_left.mpr fun x hx hi => out x hx (mem_union_left _ hi)
  apply disjoint_left.mpr
  intro x hx hi
  obtain ⟨Y, hy, hx'⟩ := mem_covered.mp hi
  exact out x hx (mem_union_right _ (mem_biUnion.mpr ⟨Y, hy, mem_union_left _ hx'⟩))

theorem exterior_after {U : Finset V} (sub : U ⊆ exteriorSet G d μ A P parts)
    (size : (U.card : ℝ) ≤ L * d) :
    2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤ (1 - r ^ 2) * d * U.card :=
  h.exterior U size (outside G parts sub).1 (outside G parts sub).2

/-- The gap survives taking whole enlarged cores together with a set
of exterior vertices larger than every stage loss. -/
theorem whole_after {U X : Finset V} {Q : Finset (Finset V)} (select : Q ⊆ P)
    (out : X ⊆ exteriorSet G d μ A P parts)
    (eq : U = X ∪ Q.biUnion (enlarged G d μ A P parts))
    (size : (U.card : ℝ) ≤ L * d) (gain : ∀ i, 1 ≤ i → i ≤ K → errorAt L r σ i * d < X.card) :
    2 * ((G.induce (U : Set V)).edgeFinset.card : ℝ) ≤ (1 - r ^ 2) * d * U.card := by
  obtain ⟨avoidA, avoidP⟩ := outside G parts out
  apply h.replacement U size
  · apply disjoint_left.mpr
    intro x hx inA
    rw [eq] at hx
    rcases mem_union.mp hx with hx | hx
    · exact disjoint_left.mp avoidA hx inA
    obtain ⟨S, hs, hit⟩ := mem_biUnion.mp hx
    rcases mem_union.mp hit with old | new
    · exact (mem_sdiff.mp (h.second.1.inside S (select hs) old)).2 inA
    obtain ⟨_, _, mem⟩ := mem_biUnion.mp new
    exact (mem_sdiff.mp (mem_filter.mp mem).1).2 (mem_union_left _ inA)
  · intro W hw
    by_cases inQ : W ∈ Q
    · right
      rw [eq]
      exact fun _ hx => mem_union_right _ (mem_biUnion.mpr ⟨W, inQ, mem_union_left _ hx⟩)
    left
    apply disjoint_left.mpr
    intro x hx hwx
    have old := mem_covered.mpr ⟨W, hw, hwx⟩
    rw [eq] at hx
    rcases mem_union.mp hx with hx | hx
    · exact disjoint_left.mp avoidP hx old
    obtain ⟨T, ht, hit⟩ := mem_biUnion.mp hx
    rcases mem_union.mp hit with inT | new
    · have sep : Disjoint T W := h.second.1.disjoint (select ht) hw (fun e => inQ (e ▸ ht))
      exact disjoint_left.mp sep inT hwx
    obtain ⟨_, _, mem⟩ := mem_biUnion.mp new
    exact (mem_sdiff.mp (mem_filter.mp mem).1).2 (mem_union_right _ old)
  · have sub : X ⊆ U \ covered P := by
      rw [eq]
      exact fun _ hx => mem_sdiff.mpr ⟨mem_union_left _ hx, disjoint_left.mp avoidP hx⟩
    exact fun i hi hk => (gain i hi hk).trans_le (Nat.cast_le.mpr (card_le_card sub))

end TwoScales

end

end TotalColoring.Extraction

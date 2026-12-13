import TotalColoring.HostRegular

/-!
# The regular replacement host of Section 4

Starting with the final parts, the degree estimate into their opposites,
and the exterior gap, construct the host on a finite type. Only the degree
threshold for the padding lemma depends on the order scale. There is no
bound on the number of parts or the order of the input graph.
-/

namespace TotalColoring.Host.Parts

open SimpleGraph Finset Extraction
open scoped Classical

noncomputable section

variable {I V : Type} (P : Parts I V) (G : SimpleGraph V) [DecidableRel G.Adj]

variable {L β : ℝ} {d : ℕ}

theorem exterior_image (T : Finset (P.Vertex G L d))
    (out : ∀ v ∈ T, ∃ x, v = .inl x ∧ P.exterior x) :
    (∀ x ∈ T.toLeft, P.exterior x) ∧ T.toLeft.map (.inl : V ↪ P.Vertex G L d) = T := by
  constructor
  · intro x hx
    obtain ⟨y, eq, hy⟩ := out (.inl x) (mem_toLeft.mp hx)
    exact Sum.inl.inj eq ▸ hy
  · ext v
    constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
      exact mem_toLeft.mp hx
    · intro hv
      obtain ⟨x, rfl, _⟩ := out v hv
      exact mem_map.mpr ⟨x, mem_toLeft.mpr hv, rfl⟩

theorem exterior_sum (A : Finset V) (out : ∀ x ∈ A, P.exterior x) :
    let T := A.map (.inl : V ↪ P.Vertex G L d)
    ∑ v ∈ T, degreeTo (P.base G L d) T v = ∑ x ∈ A, degreeTo G A x := by
  dsimp only
  rw [sum_map]
  apply sum_congr rfl
  intro x hx
  let e : V ↪ P.Vertex G L d := .inl
  have eq : (A.map e).filter ((P.base G L d).Adj (e x)) = (A.filter (G.Adj x)).map e := by
    ext v
    rw [mem_filter, mem_map, mem_map]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, adj⟩
      exact ⟨y, mem_filter.mpr ⟨hy, (P.keep_outside G (out x hx) y).mp adj⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have ha := mem_filter.mp hy
      exact ⟨⟨y, ha.1, rfl⟩, (P.keep_outside G (out x hx) y).mpr ha.2⟩
  rw [degreeTo, eq, card_map]
  rfl

def Gap (L β : ℝ) (d : ℕ) : Prop :=
  ∀ A : Finset V, (∀ x ∈ A, P.exterior x) → (A.card : ℝ) ≤ L * d →
    2 * ((G.induce (A : Set V)).edgeFinset.card : ℝ) ≤ (1 - β) * d * A.card

variable [Fintype I] [Fintype V] (R : P.Rows G L d)

theorem density (r : Ready L d) (reg : G.IsRegularOfDegree d)
    (h : P.Bounds G d L) (pad : ∀ i, Padding L d (P.prescribed G L d i) (R i))
    (gap : P.Gap G L β d) (U : Finset (P.Vertex G L d)) (small : (U.card : ℝ) ≤ L * d) :
    2 * (((P.host G R).induce (U : Set (P.Vertex G L d))).edgeFinset.card : ℝ) ≤
      (1 - min β (9 / 10)) * d * U.card := by
  refine assembled_gap _ _ (P.embed G L d) r (P.edge_disjoint G R)
    (P.nonvirtual_bound G r reg h) (P.virtual_bound G R pad small) ?_
  intro T sub away
  obtain ⟨out, eq⟩ := P.exterior_image G T (fun v hv => P.outside G (away v hv))
  have cap : (T.toLeft.card : ℝ) ≤ L * d := by
    have le : T.toLeft.card ≤ U.card := by
      rw [← card_map (.inl : V ↪ P.Vertex G L d), eq]
      exact card_le_card sub
    exact le_trans (by exact_mod_cast le) small
  rw [← eq, P.exterior_sum G _ out, card_map, sum_degreeTo_self]
  exact gap _ out cap

/-- The properties of the replacement host. Original edges are given
by `original_adj`, with the exterior and internal cases spelled out by
`original_exterior` and `original_part`. -/
structure Realized (β : ℝ) : Prop where
  padding : ∀ i, Padding L d (P.prescribed G L d i) (R i)
  regular : (P.host G R).IsRegularOfDegree d
  order : ∀ i, (Fintype.card (P.Block G L d i) : ℝ) ≤ 2001 * L * d
  virtual_degree : ∀ i x,
    9 / 10 * (d : ℝ) ≤ (P.virtuals G R).degree (P.embed G L d i x)
  contact : ∀ i x, ((P.base G L d).degree (P.embed G L d i x) : ℝ) ≤ d / 10000 + 1
  gap : ∀ U : Finset (P.Vertex G L d), (U.card : ℝ) ≤ L * d →
    2 * (((P.host G R).induce (U : Set (P.Vertex G L d))).edgeFinset.card : ℝ) ≤
      (1 - min β (9 / 10)) * d * U.card

theorem realize (r : Ready L d) (reg : G.IsRegularOfDegree d)
    (h : P.Bounds G d L) (gap : P.Gap G L β d) :
    ∃ R : P.Rows G L d, P.Realized G R β := by
  obtain ⟨R, pad⟩ := P.gadgets G r reg h
  exact ⟨R, pad, P.host_regular G R reg pad, P.block_size G r reg h,
    P.virtual_lower G R r reg h pad, P.nonvirtual_bound G r reg h, P.density G R r reg h pad gap⟩

end

end TotalColoring.Host.Parts

import TotalColoring.Cores

/-!
# List bounds in the final assembly of v66

The tolerance for a large core of type j is chosen before the walk length
is known. Once the types have a fixed upper bound, a single degree threshold
works for every core in every host. The last two lemmas use the respective
size, degree and support bounds to verify the palette hypotheses.
-/

namespace TotalColoring

open SimpleGraph Overfull

/-- A large core of type j uses one of finitely many admissible odd lengths. -/
structure LargeCoreType where
  j : ℕ
  length : ℕ
  odd : Odd length
  long : 3 ≤ length
  short : length ≤ j

namespace LargeCoreType

noncomputable def scale (t : LargeCoreType) : CoreScale :=
  ⟨1 / (t.j : ℝ), t.length, by
    have hj : 0 < t.j := lt_of_lt_of_le (by decide : 0 < 3) (t.long.trans t.short)
    positivity, t.odd, t.long⟩

private theorem finite_types (J : ℕ) : Finite {t : LargeCoreType // t.j ≤ J} := by
  let code (t : {t : LargeCoreType // t.j ≤ J}) : Fin (J + 1) × Fin (J + 1) :=
    (⟨t.val.j, Nat.lt_succ_of_le t.property⟩,
      ⟨t.val.length, Nat.lt_succ_of_le (t.val.short.trans t.property)⟩)
  apply Finite.of_injective code
  rintro ⟨⟨j, l, _, _, _⟩, _⟩ ⟨⟨k, m, _, _, _⟩, _⟩ equal
  have hj : j = k := congrArg (fun z => z.1.val) equal
  have hl : l = m := congrArg (fun z => z.2.val) equal
  subst k
  subst m
  rfl

/-- One allowance works for all the lengths up to j, even if a different
length is used for each core. -/
theorem exists_allowance (j : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : LargeCoreType, t.j = j → 3 * η ≤ t.scale.tolerance := by
  classical
  let _ := finite_types j
  let _ := Fintype.ofFinite {t : LargeCoreType // t.j ≤ j}
  let S := (Finset.univ : Finset {t : LargeCoreType // t.j ≤ j})
  by_cases ne : S.Nonempty
  · obtain ⟨u, _, hu⟩ := Finset.exists_min_image S (fun t => t.val.scale.tolerance) ne
    refine ⟨u.val.scale.tolerance / 3, div_pos u.val.scale.tolerance_pos (by norm_num), ?_⟩
    intro t ht
    have bound := hu ⟨t, ht.le⟩ (Finset.mem_univ _)
    change u.val.scale.tolerance ≤ t.scale.tolerance at bound
    linarith
  · exact ⟨1, zero_lt_one, fun t ht => (ne ⟨⟨t, ht.le⟩, Finset.mem_univ _⟩).elim⟩

end LargeCoreType

/-- Only the restrictions needed for the palette application are listed here.
Earlier stages may require smaller positive allowances. -/
structure CoreAllowances where
  μ : ℝ
  η : ℕ → ℝ
  positive : 0 < μ
  small : μ ≤ 1 / 100
  tight : 2 * μ ≤ CoreScale.tight.tolerance
  pos : ∀ j, 0 < η j
  large : ∀ t : LargeCoreType, 3 * η t.j ≤ t.scale.tolerance

namespace CoreAllowances

theorem exists_allowances : Nonempty CoreAllowances := by
  choose η pos small using LargeCoreType.exists_allowance
  refine ⟨⟨min (1 / 100) (CoreScale.tight.tolerance / 2), η, ?_, min_le_left _ _, ?_,
    pos, fun t => small t.j t rfl⟩⟩
  · exact lt_min (by norm_num) (div_pos CoreScale.tight.tolerance_pos (by norm_num))
  · linarith only [min_le_right (1 / 100 : ℝ) (CoreScale.tight.tolerance / 2)]

variable (a : CoreAllowances)

/-- The finite additive error in the column estimate for large cores. -/
def error (L : ℝ) (j : ℕ) : ℝ := 130 * (j : ℝ) ^ 3 * (L + 2) ^ 3

/-- Size requirements on the original degree, independent of host order. -/
structure Enough (L : ℝ) (J d : ℕ) : Prop where
  tightOrder : 2 * CoreScale.tight.minOrder ≤ d
  tightError : 4 ≤ a.μ * d
  largeOrder : ∀ t : LargeCoreType, t.j ≤ J → t.scale.minOrder ≤ d
  largeError : ∀ t : LargeCoreType, t.j ≤ J → max 2 (error L t.j) ≤ a.η t.j * d

theorem exists_threshold (L : ℝ) (J : ℕ) : ∃ D : ℕ, ∀ d ≥ D, a.Enough L J d := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_ge (4 / a.μ)
  let T := {t : LargeCoreType // t.j ≤ J}
  let _ := LargeCoreType.finite_types J
  let _ := Fintype.ofFinite T
  choose N hN using fun t : T => exists_nat_ge (max 2 (error L t.val.j) / a.η t.val.j)
  let bound (t : T) := max (N t) t.val.scale.minOrder
  refine ⟨max (max K (2 * CoreScale.tight.minOrder)) (Finset.univ.sup bound), ?_⟩
  intro d hd
  have base := (max_le_iff.mp hd).1
  have all (t : T) : bound t ≤ d :=
    (Finset.le_sup (f := bound) (Finset.mem_univ t)).trans (max_le_iff.mp hd).2
  refine ⟨(max_le_iff.mp base).2, ?_, ?_, ?_⟩
  · rw [mul_comm, ← div_le_iff₀ a.positive]
    exact hK.trans (by exact_mod_cast (max_le_iff.mp base).1)
  · intro t ht
    exact (max_le_iff.mp (all ⟨t, ht⟩)).2
  · intro t ht
    rw [mul_comm, ← div_le_iff₀ (a.pos t.j)]
    exact (hN ⟨t, ht⟩).trans (by exact_mod_cast (max_le_iff.mp (all ⟨t, ht⟩)).1)

end CoreAllowances

/-- Count missing colors separately on each side and impose parity or equality
of support sizes as appropriate. The two bounds are absolute counts. -/
def CoreSupports {n q : ℕ} (s : CoreShape (Fin n)) (P : Fin n → Finset (Fin q))
    (ordinary bipartite : ℝ) : Prop :=
  match s with
  | .ordinary => ∀ c, Even (CoreShape.requests P Finset.univ c) ∧
      (n - CoreShape.requests P Finset.univ c : ℕ) ≤ ordinary
  | .bipartite A B => ∀ c, CoreShape.requests P A c = CoreShape.requests P B c ∧
      (A.card - CoreShape.requests P A c : ℕ) ≤ bipartite ∧
      (B.card - CoreShape.requests P B c : ℕ) ≤ bipartite

theorem CoreSupports.columns {n q : ℕ} {s : CoreShape (Fin n)} {P : Fin n → Finset (Fin q)}
    {ordinary bipartite τ : ℝ} (h : CoreSupports s P ordinary bipartite)
    (ho : ordinary ≤ τ * s.size) (hb : bipartite ≤ τ * s.size) :
    s.columnConditions P τ := by
  cases s with
  | ordinary =>
    intro c
    refine ⟨(h c).1, ?_⟩
    rw [Fintype.card_fin]
    exact (h c).2.trans ho
  | bipartite A B =>
    exact fun c => ⟨(h c).1, (h c).2.1.trans hb, (h c).2.2.trans hb⟩

namespace RetainedCore

open CoreAllowances

variable {V : Type*} {G : SimpleGraph V} {d : ℕ} (C : RetainedCore G (d + 2))

/-- Lower bounds on retained degrees also bound the number of omitted colors
once every list has exactly the retained degree. -/
private theorem missing_of_size {α : ℝ} (P : Finset (Fin (d + 2)))
    (lower : (1 - α) * d ≤ (P.card : ℝ)) :
    (d + 2 - P.card : ℕ) ≤ α * d + 2 := by
  have cap : P.card ≤ d + 2 := by simpa using Finset.card_le_univ P
  rw [Nat.cast_sub cap]
  push_cast
  linarith

/-- In a tight core σ denotes the square root of β. In a large core L
denotes the manuscript's λ. Only the weaker lower bound m ≥ d is needed
for the larger part of a large core. -/
inductive Geometry (a : CoreAllowances) (L : ℝ) (J : ℕ) : Prop
  | tight (σ : ℝ) (nonneg : 0 ≤ σ) (small : 101 * σ ≤ a.μ)
      (lower : (1 - 100 * σ) * d ≤ (C.shape.size : ℝ))
      (upper : (C.shape.size : ℝ) ≤ (1 + 100 * σ) * d)
      (degree : let _ := C.adj
                ∀ x, (1 - a.μ) * d ≤ (C.H.degree x : ℝ))
      (supports : CoreSupports C.shape C.lists (101 * σ * d) (σ * d))
  | large (t : LargeCoreType) (typeBound : t.j ≤ J) (α : ℝ) (small : α ≤ a.η t.j)
      (lower : d ≤ C.shape.size)
      (degree : let _ := C.adj
                ∀ x, (1 - α) * d ≤ (C.H.degree x : ℝ))
      (walks : let _ := C.adj
               ∀ u v, C.shape.admissible u v →
                 (C.shape.size : ℝ) ^ (t.length - 1) / t.j ≤
                   ((C.H.finsetWalkLength t.length u v).card : ℝ))
      (supports : CoreSupports C.shape C.lists
        (2 * a.η t.j * d + error L t.j) (2 * a.η t.j * d + error L t.j))

/-- The common list and shape requirements, together with the estimates
specific to the two families of cores. -/
structure Bounds (a : CoreAllowances) (L : ℝ) (J : ℕ) : Prop where
  fits : C.shape.fits C.H
  sizes : let _ := C.adj
          ∀ x, (C.lists x).card = C.H.degree x
  geometry : C.Geometry a L J

/-- Verify the size, walk, row and column conditions of the prescribed-palette
theorem from the bounds in the dense, tight and large core statements. -/
theorem ready_of_bounds {a : CoreAllowances} {L : ℝ} {J : ℕ}
    (enough : a.Enough L J d) (bounds : C.Bounds a L J) : C.Ready := by
  let _ := C.adj
  have d0 : 0 ≤ (d : ℝ) := by positivity
  have m0 : 0 ≤ (C.shape.size : ℝ) := by positivity
  cases bounds.geometry with
  | tight σ nonneg small lower upper degree supports =>
    have μd := mul_le_mul_of_nonneg_right a.small d0
    have σd := mul_le_mul_of_nonneg_right small d0
    have σ0 := mul_nonneg nonneg d0
    have size : 3 / 4 * (d : ℝ) ≤ C.shape.size := by
      linarith only [lower, σd, σ0, μd, d0]
    have room : a.μ * d + 2 ≤ CoreScale.tight.tolerance * C.shape.size := by
      linarith only [enough.tightError, mul_le_mul_of_nonneg_left size a.positive.le,
        mul_le_mul_of_nonneg_right a.tight m0]
    apply C.ready_of_tight (by omega) bounds.fits _ _ bounds.sizes
    · intro x
      apply le_trans _ room
      apply missing_of_size
      rw [bounds.sizes]
      exact degree x
    · apply supports.columns
      · linarith only [room, σd]
      · linarith only [room, σd, σ0]
    · have h : (2 : ℝ) * CoreScale.tight.minOrder ≤ d := by
        exact_mod_cast enough.tightOrder
      exact_mod_cast (show (CoreScale.tight.minOrder : ℝ) ≤ C.shape.size by
        linarith only [h, size, d0])
    · intro _ x
      exact_mod_cast (show 9 * (C.shape.size : ℝ) ≤ 10 * C.H.degree x by
        linarith only [upper, degree x, μd, σd, σ0, d0])
  | large t typeBound α small lower degree walks supports =>
    have errors := max_le_iff.mp (enough.largeError t typeBound)
    have room : 3 * a.η t.j * d ≤ t.scale.tolerance * C.shape.size := by
      exact (mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ C.shape.size by exact_mod_cast lower)
        (mul_nonneg (by norm_num) (a.pos t.j).le)).trans
        (mul_le_mul_of_nonneg_right (a.large t) m0)
    refine ⟨t.scale, by omega, bounds.fits, (enough.largeOrder t typeBound).trans lower,
      ?_, bounds.sizes, ?_, ?_⟩
    · intro u v pair
      change 1 / (t.j : ℝ) * (C.shape.size : ℝ) ^ (t.length - 1) ≤ _
      rw [one_div, inv_mul_eq_div]
      exact walks u v pair
    · intro x
      have missing := missing_of_size (α := α) (C.lists x) (by
        rw [bounds.sizes]
        exact degree x)
      linarith only [missing, mul_le_mul_of_nonneg_right small d0, room, errors.1]
    · have col : 2 * a.η t.j * d + error L t.j ≤ t.scale.tolerance * C.shape.size := by
        linarith only [room, errors.2]
      exact supports.columns col col

end RetainedCore

/-- Data from the earlier stages of v66 on the original host. These include
the fixed vertex colors, the edge colors outside the retained graphs and
the two alternatives for the list bounds. -/
structure BoundaryData {V : Type*} (G : SimpleGraph V) (d : ℕ)
    (a : CoreAllowances) (L : ℝ) (J : ℕ) where
  boundary : Conformability.PartialTotalColoring G (Fin (d + 2))
  I : Type
  core : I → RetainedCore G (d + 2)
  disjoint : ∀ i j x y, (core i).inclusion x = (core j).inclusion y → i = j
  cover : ∀ e, boundary.edge e = none → ∃ i x, (core i).inclusion.toLineGraphEmbedding x = e
  free : ∀ i x c, c ∈ (core i).lists x → boundary.Free ((core i).inclusion x) c
  bounds : ∀ i, (core i).Bounds a L J

def BoundaryData.assembly {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {a : CoreAllowances} {L : ℝ} {J : ℕ}
    (B : BoundaryData G d a L J) (enough : a.Enough L J d) : CoreAssembly G d where
  boundary := B.boundary
  I := B.I
  core := B.core
  disjoint := B.disjoint
  cover := B.cover
  free := B.free
  ready i := (B.core i).ready_of_bounds enough (B.bounds i)

/-- The uniform degree threshold depends on the fixed allowances, λ and
the type bound. It is independent of the number and order of the cores. -/
theorem totalColoring_of_core_bounds (a : CoreAllowances) (L : ℝ) (J : ℕ) :
    ∃ D : ℕ, ∀ {V : Type*} (G : SimpleGraph V) (d : ℕ), D ≤ d →
      BoundaryData G d a L J → Nonempty (Conformability.TotalColoring G (d + 2)) := by
  obtain ⟨D, enough⟩ := a.exists_threshold L J
  exact ⟨D, fun _ d hd B => totalColoring_of_cores (B.assembly (enough d hd))⟩

end TotalColoring

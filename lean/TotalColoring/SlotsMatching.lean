import TotalColoring.SlotsMatchingEstimates

/-!
# Disjoint nonedges meeting every high-degree neighborhood

Apply simultaneous coverage to the neighborhood nonedges supplied by
the walk bounds. The construction uses a deterministic exchange argument
for the matching. Its indices and coverage counts then feed directly
into the local vertex coloring.
-/

namespace TotalColoring.LargeCore

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

theorem index_pairs {M : Finset (V × V)} (ok : M ⊆ missingPairs H univ)
    (pack : PairPacking.Packing M) :
    ∃ P : IndependentPairs H, P.t = M.card ∧
      ∀ x, (P.common x).card = (M ∩ missingPairs H (H.neighborFinset x)).card := by
  let e : Fin M.card ≃ ↥M := (Finset.equivFinOfCardEq (s := M) rfl).symm
  let p (i : Fin M.card) := (e i).val
  have mem (i) : p i ∈ M := (e i).property
  have legal (i) : (p i).1 ≠ (p i).2 ∧ ¬H.Adj (p i).1 (p i).2 :=
    (mem_filter.mp (ok (mem i))).2
  have inj : Function.Injective p := fun _ _ h => e.injective (Subtype.ext h)
  let ends (z : Fin M.card × Bool) := if z.2 then (p z.1).2 else (p z.1).1
  have unique : Function.Injective ends := by
    rintro ⟨i, b⟩ ⟨k, c⟩ eq
    have same : i = k := by
      apply inj
      apply pack _ (mem i) _ (mem k)
      unfold PairPacking.touch
      cases b <;> cases c
      · exact .inl (.inl eq)
      · exact .inr (.inl eq)
      · exact .inl (.inr eq)
      · exact .inr (.inr eq)
    subst k
    have neq := (legal i).1
    cases b <;> cases c
    · rfl
    · exact (neq eq).elim
    · exact (neq eq.symm).elim
    · rfl
  let P : IndependentPairs H := ⟨M.card, ⟨ends, unique⟩, fun i => (legal i).2⟩
  refine ⟨P, rfl, fun x => ?_⟩
  have iff (i : Fin M.card) :
      i ∈ P.common x ↔ p i ∈ missingPairs H (H.neighborFinset x) := by
    rw [IndependentPairs.common, mem_filter, missingPairs, mem_filter, mem_product,
      H.mem_neighborFinset, H.mem_neighborFinset]
    exact ⟨fun h => ⟨h.2, legal i⟩, fun h => ⟨mem_univ _, h.1⟩⟩
  apply card_bij (fun i _ => p i)
  · exact fun i hi => mem_inter.mpr ⟨mem i, (iff i).mp hi⟩
  · exact fun _ _ _ _ h => inj h
  · intro y hy
    obtain ⟨inM, found⟩ := mem_inter.mp hy
    obtain ⟨i, hi⟩ := e.surjective ⟨y, inM⟩
    have eq : p i = y := congrArg Subtype.val hi
    exact ⟨i, (iff i).mpr (eq ▸ found), eq⟩

/-- The selected nonedges cover every qualifying neighborhood, even
when its center is itself an endpoint of a selected pair. -/
theorem covering_pairs {K : ℝ} (big : 100 ≤ K) {d : ℕ} (t : LargeCoreType)
    (degree : ∀ x, H.degree x ≤ d) (size : d ≤ t.j * (Fintype.card V - d))
    (order : (Fintype.card V : ℝ) ≤ K * d) (large : threshold K t.j ≤ d)
    (walks : ∀ x y, (Fintype.card V : ℝ) ^ (t.length - 1) / t.j ≤
      ((H.finsetWalkLength t.length x y).card : ℝ)) :
    ∃ P : IndependentPairs H, 4 * P.t ≤ d ∧ ∀ x,
      5 * t.j ^ 3 * d ≤ 5 * t.j ^ 3 * H.degree x + d →
        savings K t.j * d ≤ ((P.common x).card : ℝ) := by
  let I := {x : V // 5 * t.j ^ 3 * d ≤ 5 * t.j ^ 3 * H.degree x + d}
  let F (i : I) := missingPairs H (H.neighborFinset i.val)
  have sub (i : I) : F i ⊆ missingPairs H univ := by
    intro p hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (mem_filter.mp hp).2⟩
  have pos : 0 < t.j := lt_of_lt_of_le (by decide : 0 < 3) (t.long.trans t.short)
  have h := max_le_iff.mp large
  have hundred : 100 ≤ d := (max_le_iff.mp h.2).1
  have posV : 0 < Fintype.card V := by
    by_contra! hz
    rw [show Fintype.card V - d = 0 by omega, mul_zero] at size
    omega
  have count : (Fintype.card I : ℝ) ≤ K * d :=
    (Nat.cast_le.mpr (Fintype.card_le_of_injective (fun i : I => i.val)
      Subtype.val_injective)).trans order
  obtain ⟨gap, tail⟩ := coverage_params big pos large count
  have hs : 0 < d / 4 := by omega
  obtain ⟨M, ok, pack, small, cover⟩ := PairPacking.simultaneous F sub hs gap tail posV
    (fun i => coverage_budget big pos hundred order
      (neighborhood_nonedges H t degree size h.1 walks i.val i.property))
  obtain ⟨P, eq, common⟩ := index_pairs H ok pack
  refine ⟨P, by omega, fun x hx => ?_⟩
  rw [common]
  exact cover ⟨x, hx⟩

/-- Local vertex assignment on an induced ordinary core with boundary
edges already colored. The cap can be taken to be the ceiling of 4K/ε. -/
theorem vertex_assignment {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {d : ℕ} (reg : G.IsRegularOfDegree d) (j : H.Copy G)
    (induced : ∀ x y, G.Adj (j x) (j y) → H.Adj x y)
    (vertex : W → Option (Fin (d + 2))) (edge : G.edgeSet → Option (Fin (d + 2)))
    (blank : ∀ e, edge (j.toLineGraphEmbedding e) = none)
    {K : ℝ} (big : 100 ≤ K) (t : LargeCoreType)
    (size : d ≤ t.j * (Fintype.card V - d)) (order : (Fintype.card V : ℝ) ≤ K * d)
    (large : threshold K t.j ≤ d)
    (walks : ∀ x y, (Fintype.card V : ℝ) ^ (t.length - 1) / t.j ≤
      ((H.finsetWalkLength t.length x y).card : ℝ))
    {α : ℝ} (thin : 4 * α ≤ savings K t.j)
    (degree : ∀ x, (1 - α) * d ≤ (H.degree x : ℝ)) :
    ∃ f : H.Coloring (Fin (d + 2)),
      (∀ x y, G.Adj (j x) y → y ∉ Set.range j → vertex y ≠ some (f x)) ∧
      (∀ x (e : G.edgeSet), j x ∈ e.val → edge e ≠ some (f x)) ∧
      ∀ c, (univ.filter fun x => f x = c).card ≤ ⌈4 * K / savings K t.j⌉₊ := by
  have pos : 0 < t.j := lt_of_lt_of_le (by decide : 0 < 3) (t.long.trans t.short)
  have ep := savings_pos big pos
  obtain ⟨small, rho⟩ := savings_small big pos
  have maxdeg (x : V) : H.degree x ≤ d := by
    have sub : (H.neighborFinset x).image (fun y => j y) ⊆ G.neighborFinset (j x) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      exact (G.mem_neighborFinset _ _).mpr (j.toHom.map_adj ((H.mem_neighborFinset _ _).mp hy))
    have step := card_le_card sub
    rw [card_image_of_injective _ (show Function.Injective (fun y => j y) from j.injective),
      H.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, reg (j x)] at step
    exact step
  obtain ⟨P, short, cover⟩ := covering_pairs H big t maxdeg size order large walks
  let v := ⌈4 * K / savings K t.j⌉₊
  have cap := (div_le_iff₀ ep).mp (Nat.le_ceil (4 * K / savings K t.j))
  have two : 2 ≤ v := by
    by_contra! h
    have c : (v : ℝ) ≤ 1 := by exact_mod_cast (show v ≤ 1 by omega)
    change 4 * K ≤ (v : ℝ) * savings K t.j at cap
    linarith only [cap, small, big, mul_le_mul_of_nonneg_right c ep.le]
  have budget : (Fintype.card V : ℝ) ≤ savings K t.j * d / 4 * v := by
    change 4 * K ≤ (v : ℝ) * savings K t.j at cap
    linarith only [order, mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α := ℝ) d)]
  have rich (x : V) (_ : x ∉ P.paired) (high : (1 - savings K t.j) * d ≤ (H.degree x : ℝ)) :
      savings K t.j * d ≤ ((P.common x).card : ℝ) := by
    apply cover
    have le : 5 * (t.j : ℝ)^3 * (d : ℝ) ≤ 5 * (t.j : ℝ)^3 * H.degree x + d := by
      linarith only [mul_le_mul_of_nonneg_left high (by positivity : 0 ≤ 5 * (t.j : ℝ)^3),
        mul_le_mul_of_nonneg_right rho (Nat.cast_nonneg (α := ℝ) d)]
    exact_mod_cast le
  obtain ⟨f, out, old, _, bound⟩ := P.color_in_host reg j induced vertex edge blank
    ep small thin v two budget short degree rich
  exact ⟨f, out, old, bound⟩

end TotalColoring.LargeCore

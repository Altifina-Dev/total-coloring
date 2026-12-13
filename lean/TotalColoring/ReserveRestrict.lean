import TotalColoring.ReserveRestrictBasic
import TotalColoring.RoundRemainder
import TotalColoring.SplitRegular
import TotalColoring.SplitError

/-! Section 5. Restriction removes at most one artificial incidence at
each vertex. The original graph can also have two missing incidences
per vertex, hence at most one missing internal edge per vertex in a
tested set. -/

namespace TotalColoring.Reserve

open Finset SimpleGraph Restore Split

variable {V C I : Type} {d N : ℕ} {σ : ℝ}

theorem edges_layer (i : C) (P : SimpleGraph (C × V)) [DecidableRel P.Adj] (S : Finset V) :
    edges P (layer i S) = edges (restrict i P) S := by
  have eq : ∑ z ∈ layer i S, Extraction.degreeTo P (layer i S) z =
      ∑ x ∈ S, Extraction.degreeTo (restrict i P) S x := by
    rw [layer, sum_map]
    refine sum_congr rfl fun x _ => ?_
    rw [Extraction.degreeTo, filter_map, card_map]
    rfl
  rw [Extraction.sum_degreeTo_self, Extraction.sum_degreeTo_self] at eq
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) eq

variable [Fintype V] [Fintype C]

theorem restrict_degree [DecidableEq C] (i : C) (P H : SimpleGraph (C × V))
    [DecidableRel P.Adj] [DecidableRel H.Adj] (sub : H ≤ P)
    (outside : ∀ x, ((P.neighborFinset (i, x)).filter fun z => i ≠ z.1).card ≤ 1) (x : V) :
    H.degree (i, x) = (restrict i H).degree x ∨
    H.degree (i, x) = (restrict i H).degree x + 1 := by
  have eq : ((H.neighborFinset (i, x)).filter fun z => i = z.1) =
      layer i ((restrict i H).neighborFinset x) := by
    ext ⟨j, y⟩
    rw [mem_filter, mem_neighborFinset, mem_layer, mem_neighborFinset, restrict_adj]
    change H.Adj (i, x) (j, y) ∧ i = j ↔ i = j ∧ H.Adj (i, x) (i, y)
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨rfl, e⟩
    · rintro ⟨rfl, e⟩
      exact ⟨e, rfl⟩
  have inc : H.neighborFinset (i, x) ⊆ P.neighborFinset (i, x) :=
    fun z hz => (P.mem_neighborFinset _ _).mpr (sub ((H.mem_neighborFinset _ _).mp hz))
  have loss := (card_le_card (filter_subset_filter (fun z => i ≠ z.1) inc)).trans (outside x)
  have total := card_filter_add_card_filter_not (s := H.neighborFinset (i, x)) (fun z => i = z.1)
  rw [eq, card_layer, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at total
  simp only [ne_eq] at loss
  omega

variable [DecidableEq V]

omit [Fintype C] in
private theorem missing_edges (G T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel T.Adj]
    (inside : T ≤ G) (miss : ∀ x, (G.neighborFinset x \ T.neighborFinset x).card ≤ 2)
    (S : Finset V) : 0 ≤ edges G S - edges T S ∧ edges G S - edges T S ≤ S.card := by
  have row (x : V) (_ : x ∈ S) : Extraction.degreeTo (G \ T) S x ≤ 2 := by
    have inc : S.filter ((G \ T).Adj x) ⊆ (G \ T).neighborFinset x :=
      fun _ hy => ((G \ T).mem_neighborFinset _ _).mpr (mem_filter.mp hy).2
    have bound := card_le_card inc
    rw [neighborFinset_sdiff] at bound
    unfold Extraction.degreeTo
    exact_mod_cast bound.trans (miss x)
  have total := sum_le_sum row
  rw [Extraction.sum_degreeTo_self, sum_const, nsmul_eq_mul] at total
  rw [← Round.edges_sub G T inside S, add_sub_cancel_right]
  unfold edges
  exact ⟨by positivity, by linarith only [total]⟩

omit [Fintype C] in
theorem restrict_edges (i : C) (G : SimpleGraph V) (P H : SimpleGraph (C × V))
    [DecidableRel G.Adj] [DecidableRel P.Adj] [DecidableRel H.Adj]
    (inside : restrict i P ≤ G)
    (miss : ∀ x, (G.neighborFinset x \ (restrict i P).neighborFinset x).card ≤ 2)
    (dp : 1 ≤ d) (nn : 0 ≤ σ) (one : σ ≤ 1)
    (approx : ∀ T : Finset (C × V), T.card ≤ N →
      |edges H T - σ * edges P T| ≤ 22 * err d * T.card)
    (S : Finset V) (hs : S.card ≤ N) :
    |edges (restrict i H) S - σ * edges G S| ≤ 23 * err d * S.card := by
  have near := approx (layer i S) (by rwa [card_layer])
  rw [edges_layer, edges_layer, card_layer, abs_le] at near
  obtain ⟨lo, hi⟩ := missing_edges G _ inside miss S
  have low := mul_nonneg nn lo
  have high := mul_le_mul one hi lo zero_le_one
  have unit : 1 ≤ err d := by simpa [err] using err_mono dp
  have slack := mul_le_mul_of_nonneg_right unit (Nat.cast_nonneg (α := ℝ) S.card)
  rw [abs_le]
  constructor <;> linarith only [low, high, slack, near.1, near.2]

variable [DecidableEq I]

omit [DecidableEq V] in
theorem class_restrict_eq (i : C) (H : SimpleGraph (C × V)) [DecidableRel H.Adj]
    (lab : V → V → I) (lab' : C × V → C × V → I) (c : I)
    (same : ∀ x y, lab' (i, x) (i, y) = lab x y)
    (off : ∀ x z, H.Adj (i, x) z → i ≠ z.1 → lab' (i, x) z ≠ c) (x : V) :
    classCount H lab' (i, x) c = classCount (restrict i H) lab x c := by
  have eq : ((H.neighborFinset (i, x)).filter fun z => lab' (i, x) z = c) =
      layer i (((restrict i H).neighborFinset x).filter fun y => lab x y = c) := by
    ext ⟨j, y⟩
    rw [mem_filter, mem_neighborFinset, mem_layer, mem_filter, mem_neighborFinset, restrict_adj]
    constructor
    · rintro ⟨adj, label⟩
      have e : i = j := by_contra fun ne => off x (j, y) adj ne label
      subst j
      exact ⟨rfl, adj, (same x y).symm.trans label⟩
    · rintro ⟨e, adj, label⟩
      change i = j at e
      subst j
      exact ⟨adj, (same x y).trans label⟩
  rw [classCount, eq, card_layer]
  rfl

theorem restrict_class (i : C) (G : SimpleGraph V) (P H : SimpleGraph (C × V))
    [DecidableRel G.Adj] [DecidableRel P.Adj] [DecidableRel H.Adj]
    (sub : H ≤ P) (inside : restrict i P ≤ G)
    (miss : ∀ x, (G.neighborFinset x \ (restrict i P).neighborFinset x).card ≤ 2)
    (lab : V → V → I) (lab' : C × V → C × V → I) (c : I)
    (same : ∀ x y, lab' (i, x) (i, y) = lab x y)
    (off : ∀ x z, P.Adj (i, x) z → i ≠ z.1 → lab' (i, x) z ≠ c)
    (nn : 0 ≤ σ) (small : σ ≤ 1 / 4)
    (approx : ∀ z c, |(classCount H lab' z c : ℝ) - σ * classCount P lab' z c| ≤ 4)
    (x : V) : |(classCount (restrict i H) lab x c : ℝ) - σ * classCount G lab x c| ≤ 5 := by
  have near := approx (i, x) c
  rw [class_restrict_eq i H lab lab' c same (fun y z e => off y z (sub e)),
    class_restrict_eq i P lab lab' c same off, abs_le] at near
  let T := restrict i P
  let p (y : V) := lab x y = c
  have inc : T.neighborFinset x ⊆ G.neighborFinset x :=
    fun y hy => (G.mem_neighborFinset _ _).mpr (inside ((T.mem_neighborFinset _ _).mp hy))
  have subcount := filter_subset_filter p inc
  have loss : (G.neighborFinset x).filter p \ (T.neighborFinset x).filter p ⊆
      G.neighborFinset x \ T.neighborFinset x := by
    intro y hy
    obtain ⟨keep, out⟩ := mem_sdiff.mp hy
    obtain ⟨mem, label⟩ := mem_filter.mp keep
    exact mem_sdiff.mpr ⟨mem, fun h => out (mem_filter.mpr ⟨h, label⟩)⟩
  have lo : (classCount T lab x c : ℝ) ≤ classCount G lab x c :=
    Nat.cast_le.mpr (card_le_card subcount)
  have hi : (classCount G lab x c : ℝ) ≤ classCount T lab x c + 2 := by
    have a := (card_le_card loss).trans (miss x)
    have b := card_sdiff_add_card_eq_card subcount
    have h : classCount G lab x c ≤ classCount T lab x c + 2 := by
      change ((G.neighborFinset x).filter p).card ≤ ((T.neighborFinset x).filter p).card + 2
      omega
    exact_mod_cast h
  have low := mul_le_mul_of_nonneg_left lo nn
  have high := mul_le_mul_of_nonneg_left hi nn
  unfold T at low high
  rw [abs_le]
  constructor <;> linarith only [low, high, small, near.1, near.2]

end TotalColoring.Reserve

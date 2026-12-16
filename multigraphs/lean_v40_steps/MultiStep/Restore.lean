import MultiStep.Return
import MultiTotalNext.PadUnion

/-!
## Returning with restored edge names

The walk uses the active graph. The cut comparison may use a larger
set of names on the same vertex type. In particular one may adjoin
all restored edges in a second summand while leaving the actual reserve,
its incidences and its internal counts unchanged.
-/

namespace MultiTotal.Walk

open Finset Matrix TotalColoring.StoppedWalk
open scoped Classical

variable {V E F I : Type}

theorem star_overlay_left (G : Graph V E) (J : Graph V F) (R : Finset E) (x : V) :
    (G.overlay J).star (R.map Function.Embedding.inl) x =
      (G.star R x).map Function.Embedding.inl := by
  ext e
  cases e <;> simp [Graph.Inc, Graph.overlay]

private theorem mem_bundle_iff [Fintype E] (G : Graph V E) (x y : V) (e : E) :
    e ∈ G.bundle x y ↔ x ≠ y ∧ G.Inc x e ∧ G.Inc y e :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

private theorem mem_inside_iff [Fintype E] (G : Graph V E) (U : Finset V) (e : E) :
    e ∈ G.inside U ↔ G.a e ∈ U ∧ G.b e ∈ U :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

variable [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

theorem actual_overlay_left (G : Graph V E) (J : Graph V F) (R : Finset E) (u : ℝ) :
    actual (G.overlay J) (R.map Function.Embedding.inl) u = actual G R u := by
  ext x y
  have names : R.map Function.Embedding.inl ∩ (G.overlay J).bundle x y =
      (R ∩ G.bundle x y).map Function.Embedding.inl := by
    ext e
    cases e <;> simp [mem_bundle_iff, Graph.Inc, Graph.overlay]
  rw [actual_apply, actual_apply, names, card_map]

theorem count_overlay_left (G : Graph V E) (J : Graph V F) (R : Finset E) (U : Finset V) :
    Factor.count (G.overlay J) (R.map Function.Embedding.inl) U = Factor.count G R U := by
  have names : (G.overlay J).inside U ∩ R.map Function.Embedding.inl =
      (G.inside U ∩ R).map Function.Embedding.inl := by
    ext e
    cases e <;> simp [mem_inside_iff, Graph.overlay]
  rw [Factor.count, Factor.count, names, card_map]

namespace ReserveData

variable [Fintype V] [Fintype I] [DecidableEq V]
    {G : Graph V E} {R : Finset E} {D : V → ℝ} {A B : I → Finset V} {S O : Finset V}
    {d : ℕ} {N γ η u t l ε n k β α w a b t₀ L : ℝ}
    (p : ReserveData G R D A B S d N γ η u t l)

local notation "Q" => step A B (actual G R u)

include p

theorem overlay_step (J : Graph V F) (x y : V) :
    actual (G.overlay J) (R.map Function.Embedding.inl) u x y ≤ (Q) x y := by
  rw [actual_overlay_left, step, Matrix.add_apply]
  exact le_add_of_nonneg_right
    (short_nonneg A B _ (fun z => sub_nonneg.mpr (p.kbase.row z)) x y)

theorem returns_restored {J : Graph V F} {H Z K R' : Finset F}
    (small : 1000 * η ≤ 1) {m : V → I → ℝ}
    (same : ∀ x ∈ S, ∀ i, m x i = coreMass G R A B u x i)
    (cutData : CutData J H Z K R' S O (fun i => A i ∪ B i) (Q) d n k β α u w a b)
    (tiny : 2.5 * β ≤ 0.9 * n) (lp : 0 < L) (tp : 0 < t₀) (en : 0 ≤ ε)
    (enough : 4 / t₀ ≤ n)
    (budget : t₀ + 2 * (100 / γ) ^ 2 * k + 600 * n * ε / γ ≤ 1 / L) :
    Stage.Returns S (Q) (assign S m ε) (duration γ ((t₀ * β)^2 / (16 * n))) d L := by
  have large (i : I) : 0.49 * (d : ℝ) ≤ ((A i ∪ B i).card : ℝ) :=
    (p.pairs i).size.trans (max_le
      (Nat.cast_le.mpr (card_le_card subset_union_left))
      (Nat.cast_le.mpr (card_le_card subset_union_right)))
  have size (i : I) : 0.99 * width (A i) (B i) ≤ min ((A i).card : ℝ) (B i).card := by
    have slack := mul_le_mul_of_nonneg_right small p.scale.dp.le
    have low := (p.pairs i).size
    have sides := sides_large (p.pairs i)
    apply le_min <;> linarith only [sides.1, sides.2, low, slack, p.scale.dp]
  have no (i : I) : Disjoint (A i ∪ B i) S :=
    disjoint_left.mpr fun x hx hs => p.zones.out x hs i hx
  intro x hx ex
  exact return_of_cut_data p.loss.1 A B p.zones.ab p.zones.dis size p.lower cutData
    (fun y => or_iff_not_imp_left.mpr (p.zones.cover y)) no tiny large p.scale.gp
    lp tp en enough budget p.cap x (p.ordinary same hx ex)

end ReserveData
end MultiTotal.Walk

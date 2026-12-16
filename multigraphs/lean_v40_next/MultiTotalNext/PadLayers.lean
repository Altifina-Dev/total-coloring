import MultiTotalNext.RoundHost

/-!
## Returning the split to the original edge names

Give each copy the original incidence label. Artificial edges can be
assigned any one label. After removing them, transfer the degree, class
and induced-edge estimates to the original graph without changing any
of the labels or combining parallel edges.
-/

namespace MultiTotal.Factor

open Finset TotalColoring.Split TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I : Type} (G : Graph V E)

def copyLab (lab : V → E → I) (a : I) (x : V × Bool) : DoubleEdge V E → I
  | .inl (e, _) => lab x.1 e
  | .inr _ => a

def inLayer (i : Bool) : E ↪ DoubleEdge V E where
  toFun e := .inl (e, i)
  inj' _ _ eq := congrArg Prod.fst (Sum.inl.inj eq)

theorem inLayer_apply (i : Bool) (e : E) :
    inLayer (V := V) i e = Sum.inl (e, i) := rfl

variable [Fintype E] [DecidableEq E] [DecidableEq V]

theorem layer_star (F : Finset (DoubleEdge V E)) (i : Bool) (x : V) :
    (doubleHost G).star (F ∩ layers univ ∅) (x, i) =
      (G.star (layerPart F i) x).map (inLayer i) := by
  ext e
  rcases e with ⟨e, j⟩ | y
  · by_cases eq : j = i
    · subst j
      simp [layers, layerPart, inLayer_apply, inc_layer]
    · simp [layers, layerPart, inLayer_apply, inc_layer, eq, Ne.symm eq]
  · simp [layers, inLayer_apply]

theorem layer_full (i : Bool) :
    layerPart (layers univ (∅ : Finset V) : Finset (DoubleEdge V E)) i = univ := by
  ext; simp [layerPart, layers]

theorem layer_inter (F : Finset (DoubleEdge V E)) (i : Bool) :
    layerPart (F ∩ layers univ ∅) i = layerPart F i := by
  ext; simp [layerPart, layers]

variable [DecidableEq I] {lab : V → E → I} {a : I}

theorem layer_class (F : Finset (DoubleEdge V E)) (i : Bool) (x : V) (q : I) :
    classCount (doubleHost G) (copyLab lab a) (F ∩ layers univ ∅) (x, i) q =
      classCount G lab (layerPart F i) x q := by
  rw [classCount, layer_star, filter_map, card_map]
  rfl

structure OnOriginal (R H : Finset E) (lab : V → E → I) (d n j k h : ℕ) : Prop where
  degrees : Degrees d j k h
  sep : Disjoint R H
  regR : ∀ x, (G.star R x).card = k ∨ (G.star R x).card + 1 = k
  regH : ∀ x, (G.star H x).card = h ∨ (G.star H x).card + 1 = h
  classes : ∀ x q,
    |(classCount G lab R x q : ℝ) - share j * classCount G lab univ x q| ≤ 6
  closeR : ∀ S : Finset V, S.card ≤ n →
    |count G R S - share j * count G univ S| ≤ 23 * err d * S.card
  closeH : ∀ S : Finset V, S.card ≤ n →
    |count G H S - (1 - share j) * count G univ S| ≤ 23 * err d * S.card

variable {d n j k h : ℕ} {β : ℝ}

omit [DecidableEq V] in
theorem Factors.on_original {R H : Finset E}
    (data : Factors G univ R H lab d n j k h β) : OnOriginal G R H lab d n j k h := by
  refine ⟨data.degrees, data.sep, fun x => .inl (data.regR x), fun x => .inl (data.regH x),
    fun x q => (data.classes x q).trans (by norm_num), ?_, ?_⟩
  · intro S hs
    apply (data.closeR S hs).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by unfold err; positivity))
      (Nat.cast_nonneg _)
  · intro S hs
    apply (data.closeH S hs).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by unfold err; positivity))
      (Nat.cast_nonneg _)

variable [Fintype V]

theorem Factors.on_layer {A R H : Finset (DoubleEdge V E)}
    (data : Factors (doubleHost G) A R H (copyLab lab a) d n j k h β)
    (copies : Copies (doubleHost G) Prod.snd A (layers univ ∅))
    (dp : 1 ≤ d) (hj : 2 ≤ j) (i : Bool) :
    OnOriginal G (layerPart R i) (layerPart H i) lab d n j k h := by
  obtain ⟨r, s, c, u, v⟩ := data.restrict (doubleHost G)
    (copies.local_copy (doubleHost G) Prod.snd i) dp hj
  let W := (univ : Finset (V × Bool)).filter fun x => x.2 = i
  have mem (x : V) : (x, i) ∈ W := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have sub (S : Finset V) : S ×ˢ ({i} : Finset Bool) ⊆ W := by
    rintro ⟨x, b⟩ hb
    exact mem_filter.mpr ⟨mem_univ _, mem_singleton.mp (mem_product.mp hb).2⟩
  have card (S : Finset V) : (S ×ˢ ({i} : Finset Bool)).card = S.card := by simp
  refine ⟨data.degrees, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine disjoint_left.mpr fun e he hf => ?_
    exact disjoint_left.mp data.sep (mem_filter.mp he).2 (mem_filter.mp hf).2
  · intro x
    simpa only [layer_star, card_map] using r (x, i) (mem x)
  · intro x
    simpa only [layer_star, card_map] using s (x, i) (mem x)
  · intro x q
    have cx := c (x, i) (mem x) q
    have full := layer_class G (lab := lab) (a := a) (layers univ ∅) i x q
    rw [inter_self, layer_full] at full
    rw [layer_class, full] at cx
    exact cx
  · intro S hs
    have us := u _ (sub S) ((card S).trans_le hs)
    rw [layer_count, layer_count, layer_inter, layer_full, card] at us
    exact us
  · intro S hs
    have vs := v _ (sub S) ((card S).trans_le hs)
    rw [layer_count, layer_count, layer_inter, layer_full, card] at vs
    exact vs

end
end MultiTotal.Factor

import TotalColoring.ExtractionProject

/-!
# Growth inside a surviving cell

To start the alternating construction at a vertex `z`, maximize the
edge count between two sets minus the degree threshold times their
combined size. Removing a single vertex proves both minimum degree
conditions. The second set consists of neighbors of `z`.

Two successive neighborhood updates preserve the second set and enlarge
the union of the two sets. If a vertex is still outside that larger union,
it had fewer than twice the threshold many neighbors in the old union.
The cut bound therefore forces a definite increase until the cell is full.
-/

namespace TotalColoring.Extraction

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An update keeps only vertices of the cell with enough neighbors in the input. -/
def expand (X : Finset V) (a : ℝ) (S : Finset V) : Finset V :=
  X.filter fun x => a ≤ degreeTo G S x

def step (X : Finset V) (a : ℝ) (S : Finset V) := expand G X a (expand G X a S)

def reached (X : Finset V) (a : ℝ) (S : Finset V) := S ∪ expand G X a S

theorem expand_mono (X : Finset V) (a : ℝ) {S T : Finset V} (h : S ⊆ T) :
    expand G X a S ⊆ expand G X a T := by
  intro x hx
  obtain ⟨hin, hdeg⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hin, hdeg.trans (degreeTo_mono G h x)⟩

theorem degreeTo_union_le (S T : Finset V) (x : V) :
    degreeTo G (S ∪ T) x ≤ degreeTo G S x + degreeTo G T x := by
  unfold degreeTo
  rw [filter_union]
  exact_mod_cast card_union_le _ _

theorem cross_erase {A : Finset V} (B : Finset V) {x : V} (hx : x ∈ A) :
    cross G (A.erase x) B + degreeTo G B x = cross G A B :=
  sum_erase_add _ _ hx

variable [Fintype V] {d : ℕ} {a s : ℝ} {X : Finset V}

/-- The threshold `a` will equal `s d / (200 L)` in a cell of order at most `2 L d`. -/
structure WalkCell (X : Finset V) (d : ℕ) (s a : ℝ) : Prop where
  positive : 0 < d
  scale : 0 < s
  small : s ≤ 1 / 10
  threshold : 0 < a
  rate : a ≤ d / 10
  cost : X.card * a ≤ s / 100 * d ^ 2
  cap : ∀ x, G.degree x ≤ d
  lower : ∀ x ∈ X, 9 / 10 * (d : ℝ) ≤ degreeTo G X x
  cuts : RobustCut G d (s / 2 * d ^ 2) X

theorem WalkCell.seed (h : WalkCell G X d s a) {z : V} (hz : z ∈ X) :
    ∃ B : Finset V, B ⊆ X.filter (G.Adj z) ∧ B ⊆ step G X a B ∧
      (d : ℝ) / 2 ≤ B.card := by
  let N := X.filter (G.Adj z)
  let choices := X.powerset ×ˢ N.powerset
  let value := fun p : Finset V × Finset V =>
    cross G p.1 p.2 - ((p.1.card : ℝ) + p.2.card) * a
  have full : (X, N) ∈ choices := by simp [choices]
  obtain ⟨⟨A, B⟩, mem, best⟩ := exists_max_image choices value ⟨_, full⟩
  have subA : A ⊆ X := mem_powerset.mp (mem_product.mp mem).1
  have subB : B ⊆ N := mem_powerset.mp (mem_product.mp mem).2
  have inX : N ⊆ X := filter_subset _ _
  have intoB : A ⊆ expand G X a B := by
    intro x hx
    refine mem_filter.mpr ⟨subA hx, ?_⟩
    have test := best (A.erase x, B) (mem_product.mpr
      ⟨mem_powerset.mpr ((erase_subset x A).trans subA), mem_powerset.mpr subB⟩)
    have count : ((A.erase x).card : ℝ) + 1 = A.card := by exact_mod_cast card_erase_add_one hx
    dsimp only [value] at test
    linarith only [test, cross_erase G B hx, congrArg (fun y : ℝ => y * a) count]
  have intoA : B ⊆ expand G X a A := by
    intro x hx
    refine mem_filter.mpr ⟨inX (subB hx), ?_⟩
    have test := best (A, B.erase x) (mem_product.mpr
      ⟨mem_powerset.mpr subA, mem_powerset.mpr ((erase_subset x B).trans subB)⟩)
    have count : ((B.erase x).card : ℝ) + 1 = B.card := by exact_mod_cast card_erase_add_one hx
    dsimp only [value] at test
    rw [cross_comm G A (B.erase x), cross_comm G A B] at test
    linarith only [test, cross_erase G A hx, congrArg (fun y : ℝ => y * a) count]
  refine ⟨B, subB, intoA.trans (expand_mono G X a intoB), ?_⟩
  have hd : 0 < (d : ℝ) := by exact_mod_cast h.positive
  have deg : 9 / 10 * (d : ℝ) ≤ N.card := h.lower z hz
  have edges : (N.card : ℝ) * (9 / 10 * d) ≤ cross G X N := by
    rw [cross_comm]
    calc
      _ = ∑ _x ∈ N, 9 / 10 * (d : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun x hx => h.lower x (inX hx)
  have sizeN : (N.card : ℝ) ≤ X.card := by exact_mod_cast card_le_card inX
  have first := best (X, N) full
  dsimp only [value] at first
  have top := cross_le_degree G h.cap B A
  rw [cross_comm] at top
  have pos := h.threshold
  apply le_of_mul_le_mul_right _ hd
  linarith only [first, top, edges, h.cost, mul_le_mul_of_nonneg_right deg hd.le,
    mul_le_mul_of_nonneg_right sizeN pos.le, mul_le_mul_of_nonneg_right h.small (sq_nonneg (d : ℝ)),
    show 0 ≤ ((A.card : ℝ) + B.card) * a by positivity, sq_nonneg (d : ℝ)]

theorem WalkCell.growth (h : WalkCell G X d s a) {B : Finset V}
    (inside : B ⊆ X) (stable : B ⊆ step G X a B)
    (large : (d : ℝ) / 2 ≤ B.card) :
    reached G X a (step G X a B) = X ∨
      (reached G X a B).card + s * (d : ℝ) / 4 ≤ (reached G X a (step G X a B)).card := by
  let W := reached G X a B
  let W' := reached G X a (step G X a B)
  have old : W ⊆ W' := union_subset_union stable (expand_mono G X a stable)
  have sub : W ⊆ X := union_subset inside (filter_subset _ _)
  have sub' : W' ⊆ X := union_subset (filter_subset _ _) (filter_subset _ _)
  have few (x : V) (hx : x ∈ X \ W') : degreeTo G W x ≤ 2 * a := by
    obtain ⟨xin, xout⟩ := mem_sdiff.mp hx
    have old' : degreeTo G B x < a := by
      exact lt_of_not_ge fun many => xout (old (mem_union_right _
        (show x ∈ expand G X a B from mem_filter.mpr ⟨xin, many⟩)))
    have new : degreeTo G (expand G X a B) x < a := by
      exact lt_of_not_ge fun many => xout (mem_union_left _
        (show x ∈ step G X a B from mem_filter.mpr ⟨xin, many⟩))
    unfold W reached
    linarith only [old', new, degreeTo_union_le G B (expand G X a B) x]
  have hd : 0 < (d : ℝ) := by exact_mod_cast h.positive
  by_cases small : 4 * ((X \ W).card : ℝ) < d
  · left
    refine Subset.antisymm sub' fun x hx => ?_
    by_contra absent
    have bound := degreeTo_sdiff_le G X (X \ W) x
    rw [Finset.sdiff_sdiff_eq_self sub] at bound
    linarith only [hd, small, bound, h.lower x hx, h.rate, few x (mem_sdiff.mpr ⟨hx, absent⟩)]
  right
  have largeW : (B.card : ℝ) ≤ W.card := by exact_mod_cast card_le_card subset_union_left
  have cut := h.cuts W (X \ W) (union_sdiff_of_subset sub) sdiff_disjoint.symm
    (by linarith only [hd, large, largeW]) (le_of_not_gt small)
  rw [cross_comm] at cut
  have cover : X \ W ⊆ (W' \ W) ∪ (X \ W') := by
    intro x hx
    obtain ⟨hx, hnow⟩ := mem_sdiff.mp hx
    by_cases hw : x ∈ W'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hw, hnow⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hw⟩)
  have top := (cross_mono G cover (Subset.refl W)).trans (cross_union_le G _ _ _)
  have low : cross G (X \ W') W ≤ X.card * (2 * a) := by
    calc
      _ ≤ ∑ _x ∈ X \ W', 2 * a := sum_le_sum few
      _ = ((X \ W').card : ℝ) * (2 * a) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset)
        (mul_nonneg (by norm_num) h.threshold.le)
  have size : ((W' \ W).card : ℝ) + W.card = W'.card := by
    exact_mod_cast card_sdiff_add_card_eq_card old
  change (W.card : ℝ) + s * d / 4 ≤ W'.card
  apply le_of_mul_le_mul_right _ hd
  linarith only [cut, top, low, cross_le_degree G h.cap (W' \ W) W, h.cost,
    congrArg (fun y : ℝ => y * d) size, mul_nonneg h.scale.le (sq_nonneg (d : ℝ))]

omit [Fintype V] in
def iterate (X : Finset V) (a : ℝ) (B : Finset V) : ℕ → Finset V
  | 0 => B
  | n + 1 => step G X a (iterate X a B n)

theorem WalkCell.full (h : WalkCell G X d s a) {B : Finset V}
    (inside : B ⊆ X) (stable : B ⊆ step G X a B) (large : (d : ℝ) / 2 ≤ B.card)
    (k : ℕ) (time : (X.card : ℝ) ≤ k * (s * d / 4)) :
    reached G X a (iterate G X a B k) = X := by
  let R := iterate G X a B
  have hd : 0 < (d : ℝ) := by exact_mod_cast h.positive
  have grow (n : ℕ) : R n ⊆ step G X a (R n) := by
    induction n with
    | zero => exact stable
    | succ n ih => exact expand_mono G X a (expand_mono G X a ih)
  have sub (n : ℕ) : R n ⊆ X := by
    cases n
    · exact inside
    · exact filter_subset _ _
  have bound (n : ℕ) : (d : ℝ) / 2 ≤ (R n).card := by
    induction n with
    | zero => exact large
    | succ n ih => exact ih.trans (by exact_mod_cast card_le_card (grow n))
  have cond (n : ℕ) : reached G X a (R n) = X ∨
      (d : ℝ) / 2 + n * (s * d / 4) ≤ (reached G X a (R n)).card := by
    induction n with
    | zero =>
      right
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact large.trans (by exact_mod_cast card_le_card subset_union_left)
    | succ n ih =>
      have growth := h.growth G (sub n) (grow n) (bound n)
      change reached G X a (R (n+1)) = X ∨
        (reached G X a (R n)).card + s * (d : ℝ) / 4 ≤ (reached G X a (R (n+1))).card at growth
      rcases growth with full | inc
      · exact Or.inl full
      right
      have prior : (d : ℝ) / 2 + n * (s * d / 4) ≤ (reached G X a (R n)).card := by
        rcases ih with full | gain
        · rw [full] at inc
          have cap : ((reached G X a (R (n+1))).card : ℝ) ≤ X.card := by
            exact_mod_cast card_le_card (union_subset (sub (n+1)) (filter_subset _ _))
          linarith only [inc, cap, mul_pos h.scale hd]
        · exact gain
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [inc, prior]
  rcases cond k with full | impossible
  · exact full
  have cap : ((reached G X a (R k)).card : ℝ) ≤ X.card := by
    exact_mod_cast card_le_card (union_subset (sub k) (filter_subset _ _))
  exfalso
  linarith only [time, impossible, cap, hd]

end

end TotalColoring.Extraction

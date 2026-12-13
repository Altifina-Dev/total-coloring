import TotalColoring.Extraction

/-!
# Splitting the double cover along sparse cuts

The partition argument of Section 4 works on any nonempty graph of the
specified minimum degree and order. The parameter `d` is the original
degree bound. At stage `t` the cells have size at least `d/3`, and the
sum of all their boundaries is at most twice the cumulative cut budget.
Each split raises the number of cells by one. The order bound therefore
forces a stage at which every sufficiently large internal cut is dense.
-/

namespace TotalColoring.Extraction

open SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Edges from the first set to the second, counted at their first end. -/
def cross (S T : Finset V) : ℝ := ∑ x ∈ S, degreeTo G T x

theorem cross_comm (S T : Finset V) : cross G S T = cross G T S :=
  sum_degreeTo_comm G S T

theorem cross_mono {S T U W : Finset V} (left : S ⊆ U) (right : T ⊆ W) :
    cross G S T ≤ cross G U W := by
  apply le_trans (b := cross G S W)
  · exact sum_le_sum fun x _ => degreeTo_mono G right x
  · exact sum_le_sum_of_subset_of_nonneg left fun x _ _ => degreeTo_nonneg G W x

theorem cross_union {S T : Finset V} (dis : Disjoint S T) (U : Finset V) :
    cross G (S ∪ T) U = cross G S U + cross G T U :=
  sum_union dis

variable [Fintype V] {d : ℕ}

/-- The edge boundary in a graph which need not be regular. -/
def cut (S : Finset V) : ℝ := cross G S Sᶜ

theorem cut_nonneg (S : Finset V) : 0 ≤ cut G S :=
  sum_nonneg fun x _ => degreeTo_nonneg G _ x

theorem degreeTo_univ (x : V) : degreeTo G univ x = G.degree x := by
  have eq : univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
  rw [degreeTo, eq, card_neighborFinset_eq_degree]

theorem degreeTo_compl (S : Finset V) (x : V) :
    degreeTo G S x + degreeTo G Sᶜ x = G.degree x := by
  rw [← degreeTo_union G disjoint_compl_right, union_compl, degreeTo_univ]

/-- Counting from the vertices of the cut gives the lower bound used in both size tests. -/
theorem cut_lower {m : ℝ} (low : ∀ x, m ≤ G.degree x) (S : Finset V) :
    (S.card : ℝ) * (m - S.card) ≤ cut G S := by
  calc
    _ = ∑ _x ∈ S, (m - (S.card : ℝ)) := by simp [mul_sub]
    _ ≤ _ := sum_le_sum fun x _ => by
      linarith only [low x, degreeTo_compl G S x, degreeTo_le_card G S x]

/-- Small sets have large boundary per vertex. -/
theorem small_cut_order (low : ∀ x, 19 / 20 * (d : ℝ) ≤ G.degree x)
    {S : Finset V} (small : 2 * (S.card : ℝ) ≤ d) :
    (S.card : ℝ) * d ≤ 3 * cut G S := by
  have h : (d : ℝ) / 3 ≤ 19 / 20 * d - S.card := by linarith
  linarith only [cut_lower G low S,
    mul_le_mul_of_nonneg_left h (show 0 ≤ (S.card : ℝ) by positivity)]

/-- A new side of a split has at least a third of the original degree many vertices. -/
theorem split_order (hd : 0 < d) (low : ∀ x, 19 / 20 * (d : ℝ) ≤ G.degree x)
    {S : Finset V} (large : (d : ℝ) ≤ 4 * S.card)
    (few : cut G S ≤ 2 / 15 * (d : ℝ) ^ 2) : (d : ℝ) ≤ 3 * S.card := by
  by_contra! h
  have small : 3 / 5 * (d : ℝ) ≤ 19 / 20 * d - S.card := by linarith
  have sub := mul_le_mul_of_nonneg_left small (show 0 ≤ (S.card : ℝ) by positivity)
  have many := mul_le_mul_of_nonneg_right large (show 0 ≤ (d : ℝ) by positivity)
  linarith only [cut_lower G low S, sub, many, few, show 0 < (d : ℝ) ^ 2 by positivity]

theorem cut_of_split {S T : Finset V} (dis : Disjoint S T) :
    cut G S = cross G S T + cross G S (S ∪ T)ᶜ := by
  have comp : Sᶜ = T ∪ (S ∪ T)ᶜ := by
    ext x
    have : x ∈ S → x ∉ T := fun hx => disjoint_left.mp dis hx
    simp only [mem_compl, mem_union]
    tauto
  have sep : Disjoint T (S ∪ T)ᶜ :=
    disjoint_left.mpr fun x hx hn => mem_compl.mp hn (mem_union_right _ hx)
  rw [cut, comp, cross_comm, cross_union G sep, cross_comm G T, cross_comm G (S ∪ T)ᶜ]

theorem cut_of_split_le {S T : Finset V} (dis : Disjoint S T) :
    cut G S ≤ cut G (S ∪ T) + cross G S T := by
  rw [cut_of_split G dis, add_comm]
  exact add_le_add_left (cross_mono G subset_union_left (Subset.refl _)) _

theorem cut_split_sum {S T : Finset V} (dis : Disjoint S T) :
    cut G S + cut G T = cut G (S ∪ T) + 2 * cross G S T := by
  rw [cut_of_split G dis, cut_of_split G dis.symm, union_comm T S, cross_comm G T S,
    cut, cross_union G dis]
  ring

/-- The budget already used before the test at stage `t`, divided by `d²`. -/
def spent (σ : ℕ → ℝ) (t : ℕ) : ℝ := ∑ i ∈ range t, σ i

/-- Only geometric separation is needed for the splitting step. -/
structure CutScales (σ : ℕ → ℝ) (K : ℕ) : Prop where
  zero : σ 0 = 0
  positive : ∀ t, 1 ≤ t → t ≤ K → 0 < σ t
  cap : ∀ t, 1 ≤ t → t ≤ K → σ t ≤ 1 / 10
  step : ∀ t, 1 ≤ t → t ≤ K → 4 * σ (t - 1) ≤ σ t

theorem spent_succ (σ : ℕ → ℝ) (t : ℕ) : spent σ (t + 1) = spent σ t + σ t :=
  sum_range_succ _ _

theorem CutScales.spent_le {σ : ℕ → ℝ} {K : ℕ} (h : CutScales σ K)
    {t : ℕ} (ht : 1 ≤ t) (hk : t ≤ K + 1) : spent σ t ≤ 4 / 3 * σ (t - 1) := by
  induction t with
  | zero => omega
  | succ i ih =>
    rw [spent_succ, Nat.add_sub_cancel]
    by_cases hi : i = 0
    · simp [hi, spent, h.zero]
    · linarith only [ih (by omega) (by omega), h.step i (by omega) (by omega)]

/-- `B` bounds all edges between distinct cells, so the sum of the
individual boundary counts is at most `2B`. -/
structure Cells (d : ℕ) (B : ℝ) (P : Finset (Finset V)) : Prop where
  disjoint : (P : Set (Finset V)).PairwiseDisjoint id
  cover : ∀ x : V, ∃ S ∈ P, x ∈ S
  size : ∀ S ∈ P, (d : ℝ) ≤ 3 * S.card
  boundary : ∀ S ∈ P, cut G S ≤ B
  total : ∑ S ∈ P, cut G S ≤ 2 * B

variable {P : Finset (Finset V)} {B : ℝ}

theorem Cells.card_bound (h : Cells G d B P) :
    (P.card : ℝ) * d ≤ 3 * Fintype.card V := by
  have count : (∑ S ∈ P, (S.card : ℝ)) ≤ Fintype.card V := by
    have hc := card_le_univ (P.biUnion id)
    rw [card_biUnion h.disjoint] at hc
    exact_mod_cast hc
  calc
    _ = ∑ _S ∈ P, (d : ℝ) := by simp
    _ ≤ ∑ S ∈ P, 3 * (S.card : ℝ) := sum_le_sum h.size
    _ ≤ _ := by rw [← mul_sum]; linarith

theorem Cells.single [Nonempty V] (low : ∀ x, 19 / 20 * (d : ℝ) ≤ G.degree x) :
    Cells G d 0 {univ} := by
  have c : cut G univ = 0 := by simp [cut, cross, degreeTo]
  have size : (d : ℝ) ≤ 3 * (univ : Finset V).card := by
    obtain ⟨x⟩ := ‹Nonempty V›
    have deg := degreeTo_le_card G univ x
    rw [degreeTo_univ] at deg
    linarith only [deg, low x, show 0 ≤ (d : ℝ) by positivity]
  refine ⟨by simp, fun x => ⟨univ, by simp⟩, ?_, ?_, ?_⟩
  · simpa using size
  · simp [c]
  · simp [c]

/-- A deficient internal cut allows a new partition with one extra cell. -/
theorem Cells.split (hd : 0 < d) (low : ∀ x, 19 / 20 * (d : ℝ) ≤ G.degree x)
    (h : Cells G d B P) {S T : Finset V} (mem : S ∪ T ∈ P) (dis : Disjoint S T)
    (bigS : (d : ℝ) ≤ 4 * S.card) (bigT : (d : ℝ) ≤ 4 * T.card)
    {b : ℝ} (pos : 0 ≤ b) (few : cross G S T ≤ b) (bound : B + b ≤ 2 / 15 * (d : ℝ) ^ 2) :
    ∃ Q : Finset (Finset V), Q.card = P.card + 1 ∧ Cells G d (B + b) Q := by
  let R := P.erase (S ∪ T)
  have old {U : Finset V} (hu : U ∈ R) : U ∈ P := (mem_erase.mp hu).2
  have apart (U : Finset V) (hu : U ∈ R) : Disjoint (S ∪ T) U :=
    h.disjoint mem (old hu) (mem_erase.mp hu).1.symm
  have awayS (U : Finset V) (hu : U ∈ R) : Disjoint S U :=
    (apart U hu).mono_left subset_union_left
  have awayT (U : Finset V) (hu : U ∈ R) : Disjoint T U :=
    (apart U hu).mono_left subset_union_right
  have nonempty (U : Finset V) (big : (d : ℝ) ≤ 4 * U.card) : U.Nonempty := by
    have : d ≤ 4 * U.card := by exact_mod_cast big
    rw [← card_pos]
    omega
  have distinct {U W : Finset V} (hu : U.Nonempty) (a : Disjoint U W) : U ≠ W := by
    rintro rfl
    obtain ⟨x, hx⟩ := hu
    exact disjoint_left.mp a hx hx
  have freshT : T ∉ R := fun ht => distinct (nonempty T bigT) (awayT T ht) rfl
  have freshS : S ∉ insert T R := by
    intro hs
    rcases mem_insert.mp hs with eq | hs
    · exact distinct (nonempty S bigS) dis eq
    · exact distinct (nonempty S bigS) (awayS S hs) rfl
  have cutS : cut G S ≤ B + b :=
    (cut_of_split_le G dis).trans (add_le_add (h.boundary _ mem) few)
  have cutT : cut G T ≤ B + b := by
    have c := cut_of_split_le G dis.symm
    rw [union_comm T S, cross_comm G T S] at c
    exact c.trans (add_le_add (h.boundary _ mem) few)
  refine ⟨insert S (insert T R), ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [card_insert_of_notMem freshS, card_insert_of_notMem freshT, card_erase_add_one mem]
  · rw [coe_insert, coe_insert, Set.pairwiseDisjoint_insert, Set.pairwiseDisjoint_insert]
    refine ⟨⟨?_, fun U hu _ => awayT U hu⟩, ?_⟩
    · intro U hu W hw neq
      exact h.disjoint (old hu) (old hw) neq
    · intro U hu _
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact dis
      · exact awayS U hu
  · intro x
    obtain ⟨U, hu, hx⟩ := h.cover x
    by_cases eq : U = S ∪ T
    · rw [eq] at hx
      rcases mem_union.mp hx with hx | hx
      · exact ⟨S, by simp, hx⟩
      · exact ⟨T, by simp, hx⟩
    · exact ⟨U, mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨eq, hu⟩)), hx⟩
  · intro U hu
    simp only [mem_insert] at hu
    rcases hu with rfl | rfl | keep
    · exact split_order G hd low bigS (cutS.trans bound)
    · exact split_order G hd low bigT (cutT.trans bound)
    · exact h.size U (old keep)
  · intro U hu
    simp only [mem_insert] at hu
    rcases hu with rfl | rfl | keep
    · exact cutS
    · exact cutT
    · exact (h.boundary U (old keep)).trans (le_add_of_nonneg_right pos)
  · rw [sum_insert freshS, sum_insert freshT]
    have prev : (∑ U ∈ R, cut G U) + cut G (S ∪ T) ≤ 2 * B := by
      rw [sum_erase_add P (cut G) mem]
      exact h.total
    linarith only [cut_split_sum G dis, prev, few]

/-- The stopping condition for a cell. -/
def RobustCut (d : ℕ) (b : ℝ) (X : Finset V) : Prop :=
  ∀ S T : Finset V, S ∪ T = X → Disjoint S T →
    (d : ℝ) ≤ 4 * S.card → (d : ℝ) ≤ 4 * T.card → b < cross G S T

/-- The cut partition of Section 4. In the application to a bipartite
double cover, `K` is the integer part of six times the order scale. -/
theorem cut_partition [Nonempty V] (hd : 0 < d)
    (low : ∀ x, 19 / 20 * (d : ℝ) ≤ G.degree x)
    {σ : ℕ → ℝ} {K : ℕ} (scales : CutScales σ K)
    (order : 3 * (Fintype.card V : ℝ) < (K + 1 : ℝ) * d) :
    ∃ (t : ℕ) (P : Finset (Finset V)), 1 ≤ t ∧ t ≤ K ∧ P.card = t ∧
      Cells G d (spent σ t * d ^ 2) P ∧ ∀ X ∈ P, RobustCut G d (σ t * d ^ 2) X := by
  let families := univ.filter fun P : Finset (Finset V) =>
    Cells G d (spent σ P.card * d ^ 2) P
  have ne : families.Nonempty := by
    refine ⟨{univ}, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simpa [spent, scales.zero] using Cells.single G low
  obtain ⟨Q, hQ, maximal⟩ := exists_max_image families card ne
  have cells := (mem_filter.mp hQ).2
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨U, hu, _⟩ := cells.cover x
  have ht : 1 ≤ Q.card := card_pos.mpr ⟨U, hu⟩
  have hk : Q.card ≤ K := by
    by_contra! h
    have le : (K + 1 : ℝ) ≤ Q.card := by exact_mod_cast h
    exact (not_le_of_gt order)
      ((mul_le_mul_of_nonneg_right le (by positivity)).trans (cells.card_bound G))
  refine ⟨Q.card, Q, ht, hk, rfl, cells, ?_⟩
  intro X hx S T eq dis bigS bigT
  by_contra! few
  have bound : spent σ Q.card * d ^ 2 + σ Q.card * d ^ 2 ≤ 2 / 15 * (d : ℝ) ^ 2 := by
    rw [← add_mul, ← spent_succ]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h := scales.spent_le (t := Q.card + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h
    linarith only [h, scales.cap Q.card ht hk]
  have pos := scales.positive Q.card ht hk
  obtain ⟨R, count, newCells⟩ := cells.split G hd low (eq ▸ hx) dis bigS bigT
    (by positivity) few bound
  have hr : R ∈ families := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [count, spent_succ, add_mul]
    exact newCells
  have := maximal R hr
  omega

end

end TotalColoring.Extraction

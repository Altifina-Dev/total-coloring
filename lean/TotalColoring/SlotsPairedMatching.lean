import TotalColoring.SlotsBipartiteInput

/-!
# A large matching in the bipartite graph of nonedges

Color its edges by the bipartite request theorem. The largest color
class gives a matching, with its size controlled by the ratio of the
edge count to the maximum degree.
-/

namespace TotalColoring.Paired

open Finset SimpleGraph Overfull
open scoped Classical

variable {V : Type*} [DecidableEq V]

structure Matching (H : SimpleGraph V) (A B : Finset V) (M : Finset (V × V)) : Prop where
  left : ∀ p ∈ M, p.1 ∈ A
  right : ∀ p ∈ M, p.2 ∈ B
  independent : ∀ p ∈ M, ¬H.Adj p.1 p.2
  first : Set.InjOn Prod.fst (M : Set (V × V))
  second : Set.InjOn Prod.snd (M : Set (V × V))

omit [DecidableEq V] in
theorem Matching.restrict {H : SimpleGraph V} {A B : Finset V}
    {M S : Finset (V × V)} (ok : Matching H A B M) (sub : S ⊆ M) : Matching H A B S :=
  ⟨fun p hp => ok.left p (sub hp), fun p hp => ok.right p (sub hp),
    fun p hp => ok.independent p (sub hp), ok.first.mono sub, ok.second.mono sub⟩

variable [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]

omit [DecidableEq V] in
private theorem fiber_bound {X : Type*} [Fintype X] (a b : X → V)
    (inj : ∀ x y, a x = a y → b x = b y → x = y)
    (avoid : ∀ x, ¬H.Adj (a x) (b x)) {B : Finset V} (side : ∀ x, b x ∈ B)
    (x : V) [DecidableEq V] (inside : ∀ t, a t = x → H.neighborFinset x ⊆ B)
    {D : ℕ} (size : B.card ≤ D + H.degree x) :
    Fintype.card {t // a t = x} ≤ D := by
  by_cases some : ∃ t, a t = x
  · obtain ⟨t, ht⟩ := some
    let f : {z // a z = x} → ↥(B \ H.neighborFinset x) := fun z =>
      ⟨b z.val, mem_sdiff.mpr ⟨side z.val, fun h => avoid z.val
        (z.property.symm ▸ (H.mem_neighborFinset _ _).mp h)⟩⟩
    have le := Fintype.card_le_of_injective f (fun u v h => Subtype.ext
      (inj _ _ (u.property.trans v.property.symm) (congrArg Subtype.val h)))
    rw [Fintype.card_coe] at le
    have count := card_sdiff_add_card_eq_card (inside t ht)
    rw [H.card_neighborFinset_eq_degree] at count
    omega
  · have empty : IsEmpty {t // a t = x} := ⟨fun u => some ⟨u.val, u.property⟩⟩
    simp

private theorem color_nonedges (A B : Finset V) (E : Finset (V × V))
    (valid : ∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ B ∧ ¬H.Adj p.1 p.2)
    (cross : ∀ x ∈ A, H.neighborFinset x ⊆ B)
    (back : ∀ y ∈ B, H.neighborFinset y ⊆ A)
    {D : ℕ} (pos : 0 < D) (size : ∀ x, max A.card B.card ≤ D + H.degree x) :
    ∃ M, Matching H A B M ∧ E.card ≤ D * M.card := by
  let a (e : ↥E) := e.val.1
  let b (e : ↥E) := e.val.2
  have good (e : ↥E) := valid _ e.property
  have l (x : V) : Fintype.card {e // a e = x} ≤ D :=
    fiber_bound H a b (fun _ _ h g => Subtype.ext (Prod.ext h g))
      (fun e => (good e).2.2) (fun e => (good e).2.1) x
      (fun e he => he ▸ cross (a e) (good e).1) ((le_max_right _ _).trans (size x))
  have r (y : V) : Fintype.card {e // b e = y} ≤ D :=
    fiber_bound H b a (fun _ _ h g => Subtype.ext (Prod.ext g h))
      (fun e h => (good e).2.2 h.symm) (fun e => (good e).1) y
      (fun e he => he ▸ back (b e) (good e).2.1) ((le_max_left _ _).trans (size y))
  obtain ⟨slot, assigned⟩ := Requests.bipartite_request_coloring a b D rfl l r
  let part (i : Fin D) := univ.filter fun p => slot p = i
  obtain ⟨i, _, best⟩ := exists_max_image univ (fun j => (part j).card) ⟨⟨0, pos⟩, mem_univ _⟩
  let M := (part i).image Subtype.val
  have ok (p : V × V) (hp : p ∈ M) : p.1 ∈ A ∧ p.2 ∈ B ∧ ¬H.Adj p.1 p.2 := by
    obtain ⟨e, _, rfl⟩ := mem_image.mp hp
    exact good e
  have unique (p : V × V) (hp : p ∈ M) (q : V × V) (hq : q ∈ M)
      (eq : p.1 = q.1 ∨ p.2 = q.2) : p = q := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hp
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hq
    exact congrArg Subtype.val (assigned e f
      ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) eq)
  refine ⟨M, ⟨fun p hp => (ok p hp).1, fun p hp => (ok p hp).2.1, fun p hp => (ok p hp).2.2,
    fun _ hp _ hq eq => unique _ hp _ hq (.inl eq),
    fun _ hp _ hq eq => unique _ hp _ hq (.inr eq)⟩, ?_⟩
  have total : ∑ j, (part j).card = E.card := by
    simpa [part] using sum_card_fiberwise_eq_card_filter univ univ slot
  unfold M
  rw [card_image_of_injective _ Subtype.val_injective, ← total]
  exact (sum_le_sum best).trans_eq (by simp)

open private degrees_across from TotalColoring.SlotsBalance

variable {n : ℕ}

private theorem degree_total (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) {d : ℕ} {α : ℝ} (upper : ∀ x, G.degree x ≤ d)
    (lower : ∀ x, (1 - α) * d ≤ (G.degree x : ℝ)) :
    (1 - α) * S.card * d ≤ ((∑ x ∈ S, G.degree x : ℕ) : ℝ) ∧
      ∑ x ∈ S, G.degree x ≤ S.card * d := by
  constructor
  · rw [Nat.cast_sum]
    exact (show (1 - α) * S.card * d = ∑ _x ∈ S, (1 - α) * d by
      rw [sum_const, nsmul_eq_mul]; ring).trans_le (sum_le_sum fun x _ => lower x)
  · simpa using sum_le_sum (s := S) (fun x _ => upper x)

theorem large_matching (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) (fits : (CoreShape.bipartite A B).fits G)
    {d : ℕ} {α : ℝ} (pos : 0 < d) (upper : ∀ x, G.degree x ≤ d)
    (lower : ∀ x, (1 - α) * d ≤ (G.degree x : ℝ)) (thin : α ≤ 1 / 100)
    (gap : d < max A.card B.card)
    (slack : 10 * α * d ≤ ((max A.card B.card : ℕ) : ℝ) - d) :
    ∃ M, Matching G A B M ∧ 9 * max A.card B.card ≤ 10 * M.card := by
  let m := max A.card B.card
  let l := min A.card B.card
  let a := ∑ x ∈ A, G.degree x
  have ab := degrees_across G A B fits
  have high := degree_total G A upper lower
  have low := degree_total G B upper lower
  rw [← ab] at low
  have tot : (1 - α) * m * d ≤ (a : ℝ) ∧ a ≤ l * d := by
    rcases le_total A.card B.card with h | h
    · simpa only [m, l, max_eq_right h, min_eq_left h] using And.intro low.1 high.2
    · simpa only [m, l, max_eq_left h, min_eq_right h] using And.intro high.1 low.2
  have ratio : 99 * m ≤ 100 * l := by
    have up : (a : ℝ) ≤ (l : ℝ) * d := by exact_mod_cast tot.2
    have bound := le_of_mul_le_mul_right (tot.1.trans up)
      (by exact_mod_cast pos : (0 : ℝ) < d)
    exact_mod_cast (show 99 * (m : ℝ) ≤ 100 * (l : ℝ) by
      linarith only [bound, mul_le_mul_of_nonneg_right thin (Nat.cast_nonneg (α := ℝ) m)])
  have cross (x) (hx : x ∈ A) : G.neighborFinset x ⊆ B := by
    intro y hy
    rcases fits.2.2 x y ((G.mem_neighborFinset _ _).mp hy) with h | h
    · exact h.2
    · exact (disjoint_left.mp fits.1 hx h.1).elim
  have back (y) (hy : y ∈ B) : G.neighborFinset y ⊆ A := by
    intro x hx
    rcases fits.2.2 y x ((G.mem_neighborFinset _ _).mp hx) with h | h
    · exact (disjoint_left.mp fits.1 h.1 hy).elim
    · exact h.2
  let E := (A ×ˢ B).filter fun p => ¬G.Adj p.1 p.2
  have count : E.card + a = l * m := by
    have each (x) (hx : x ∈ A) :
        (∑ y ∈ B, if ¬G.Adj x y then 1 else 0) + G.degree x = B.card := by
      have eq : B.filter (fun y => ¬G.Adj x y) = B \ G.neighborFinset x := by
        ext y
        rw [mem_sdiff, G.mem_neighborFinset, mem_filter]
      rw [← card_filter, eq, ← G.card_neighborFinset_eq_degree]
      exact card_sdiff_add_card_eq_card (cross x hx)
    have prod : l * m = A.card * B.card := by
      unfold l m
      rcases le_total A.card B.card with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, mul_comm]
    unfold E a
    rw [card_filter, sum_product, ← sum_add_distrib, sum_congr rfl each, prod]
    simp
  let D := m - d + ⌊α * d⌋₊
  have cap (x) : m ≤ D + G.degree x := by
    have lost : d - G.degree x ≤ ⌊α * d⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub (upper x)]
      linarith only [lower x]
    unfold D
    omega
  have spare : 0 < m - d := Nat.sub_pos_of_lt gap
  have Dpos : 0 < D := Nat.add_pos_left spare _
  have small : 10 * D ≤ 11 * (m - d) := by
    change 10 * α * d ≤ (m : ℝ) - d at slack
    by_cases zero : α * d ≤ 0
    · have h := Nat.floor_eq_zero.mpr (show α * d < 1 by linarith)
      unfold D
      omega
    · have cast : 10 * (⌊α * d⌋₊ : ℝ) ≤ ((m - d : ℕ) : ℝ) := by
        rw [Nat.cast_sub gap.le]
        linarith only [slack, Nat.floor_le (not_le.mp zero).le]
      have : 10 * ⌊α * d⌋₊ ≤ m - d := by exact_mod_cast cast
      unfold D
      omega
  obtain ⟨M, ok, many⟩ := color_nonedges G A B E (fun p hp =>
    ⟨(mem_product.mp (mem_filter.mp hp).1).1, (mem_product.mp (mem_filter.mp hp).1).2,
      (mem_filter.mp hp).2⟩) cross back Dpos cap
  refine ⟨M, ok, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ spare
  have h : m - d + d = m := Nat.sub_add_cancel gap.le
  change 9 * m * (m - d) ≤ _
  linarith only [count, tot.2, many, Nat.mul_le_mul_right (m - d) ratio,
    Nat.mul_le_mul_right M.card small, congrArg (fun u => l * u) h]

end TotalColoring.Paired

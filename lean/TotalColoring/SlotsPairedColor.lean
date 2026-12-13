import TotalColoring.SlotsPairedConflict
import TotalColoring.SlotsPairedSide

/-!
# Common vertex colors in a large bipartite core

Reserve two disjoint private palettes, then use the remaining colors to
color pairs of nonadjacent vertices. Each pair contributes one occurrence
of its color on each side.
-/

namespace TotalColoring.Paired

open Finset SimpleGraph Overfull
open scoped Classical

variable {n d : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {A B : Finset (Fin n)}

private theorem palettes (d : ℕ) :
    ∃ U V : Finset (Fin (d + 2)), Disjoint U V ∧ U.card = d / 10 ∧ V.card = d / 10 ∧
      4 * (d : ℝ) / 5 ≤ (((U ∪ V)ᶜ : Finset (Fin (d + 2))).card : ℝ) := by
  obtain ⟨U, _, size⟩ := exists_subset_card_eq
    (show d / 10 ≤ (univ : Finset (Fin (d + 2))).card by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨V, sub, count⟩ := exists_subset_card_eq
    (show d / 10 ≤ Uᶜ.card by rw [card_compl, Fintype.card_fin]; omega)
  have disc : Disjoint U V := disjoint_left.mpr fun _ hu hv => mem_compl.mp (sub hv) hu
  refine ⟨U, V, disc, size, count, ?_⟩
  rw [card_compl, card_union_of_disjoint disc, Fintype.card_fin, size, count, div_le_iff₀
    (by norm_num : (0 : ℝ) < 5)]
  exact_mod_cast (show 4 * d ≤ (d + 2 - (d / 10 + d / 10)) * 5 by omega)

structure Coverage {V : Type*} (A B : Finset V) (v k : ℕ) (f : V → Fin (d + 2)) : Prop where
  left : ∀ c, (A.filter fun x => f x = c).card ≤ v
  right : ∀ c, (B.filter fun x => f x = c).card ≤ v
  common : k ≤ ∑ c, min (A.filter fun x => f x = c).card (B.filter fun x => f x = c).card

/-- Include the edges internal to a part. They are boundary edges and
are absent from the retained bipartite graph. -/
def conflict (extra : Fin n → Finset (Fin n)) (p q : Fin n × Fin n) : Prop :=
  joined H p q ∨ q.1 ∈ extra p.1 ∨ q.2 ∈ extra p.2

private theorem next_conflict {M : Finset (Fin n × Fin n)} (ok : Matching H A B M)
    {k : ℕ} (pos : 0 < d) (maxdeg : ∀ x, H.degree x ≤ d)
    (low : d ≤ max A.card B.card) (many : 9 * max A.card B.card ≤ 10 * M.card)
    (need : 100 * k ≤ 55 * d + max A.card B.card)
    (extra : Fin n → Finset (Fin n)) (sparse : ∀ x, ((extra x).card : ℝ) ≤ (d : ℝ) / 100)
    (S : Finset (Fin n × Fin n)) (sub : S ⊆ M) (small : S.card < k) :
    ∃ p ∈ M \ S, ((S.filter (conflict H extra p)).card : ℝ) ≤ 72 / 100 * d := by
  obtain ⟨p, hp, bound⟩ := next_pair H ok pos maxdeg low many need S sub small
  have side (f : Fin n × Fin n → Fin n) (inj : Set.InjOn f M) :
      ((S.filter (fun q => f q ∈ extra (f p))).card : ℝ) ≤ (d : ℝ) / 100 := by
    let T := S.filter fun q => f q ∈ extra (f p)
    have inside : T ⊆ M := (filter_subset _ _).trans sub
    have le : T.image f ⊆ extra (f p) := image_subset_iff.mpr fun _ h => (mem_filter.mp h).2
    have c := card_le_card le
    rw [card_image_iff.mpr (inj.mono inside)] at c
    exact (Nat.cast_le.mpr c).trans (sparse _)
  let L := S.filter fun q => q.1 ∈ extra p.1
  let R := S.filter fun q => q.2 ∈ extra p.2
  have cover : S.filter (conflict H extra p) ⊆ S.filter (joined H p) ∪ (L ∪ R) := by
    intro q hq
    obtain ⟨mem, h | h | h⟩ := mem_filter.mp hq
    · exact mem_union_left _ (mem_filter.mpr ⟨mem, h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem, h⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem, h⟩))
  have card := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le L R) _))
  refine ⟨p, hp, (Nat.cast_le.mpr card).trans ?_⟩
  rw [Nat.cast_add, Nat.cast_add]
  have left : (L.card : ℝ) ≤ (d : ℝ) / 100 := side Prod.fst ok.first
  have right : (R.card : ℝ) ≤ (d : ℝ) / 100 := side Prod.snd ok.second
  linarith only [bound, left, right]

omit [DecidableRel H.Adj] in
private theorem combine (fits : (CoreShape.bipartite A B).fits H)
    {U V : Finset (Fin (d + 2))} (disc : Disjoint U V)
    {S : Finset (Fin n × Fin n)} {g : Fin n × Fin n → Fin (d + 2)}
    {ban : Fin n → Finset (Fin (d + 2))} {v : ℕ}
    {extra : Fin n → Finset (Fin n)} (symm : ∀ x y, y ∈ extra x → x ∈ extra y)
    (nocross : ∀ x ∈ A, ∀ y ∈ B, y ∉ extra x)
    (pair : Good S (U ∪ V)ᶜ (fun p => ban p.1 ∪ ban p.2) (conflict H extra) v g)
    {f h : Fin n → Fin (d + 2)}
    (left : Filled A U ban S Prod.fst extra g v f)
    (right : Filled B V ban S Prod.snd extra g v h) :
    ∃ c : H.Coloring (Fin (d + 2)), (∀ x, c x ∉ ban x) ∧
      (∀ x y, y ∈ extra x → c x ≠ c y) ∧ Coverage A B v S.card c := by
  let c (x) := if x ∈ A then f x else h x
  have onA (x) (hx : x ∈ A) : c x = f x := ite_eq_left hx
  have onB (y) (hy : y ∈ B) : c y = h y :=
    ite_eq_right (fun ha => disjoint_left.mp fits.1 ha hy)
  have across (x) (hx : x ∈ A) (y) (hy : y ∈ B) (adj : H.Adj x y) : c x ≠ c y := by
    rw [onA _ hx, onB _ hy]
    intro eq
    rcases left.source _ hx with u | ⟨p, hp, rfl, a⟩ <;>
      rcases right.source _ hy with w | ⟨q, hq, rfl, b⟩
    · exact disjoint_left.mp disc u (eq.symm ▸ w)
    · exact mem_compl.mp (pair.allowed _ hq).1 (mem_union_left _ ((eq.trans b) ▸ u))
    · exact mem_compl.mp (pair.allowed _ hp).1 (mem_union_right _ ((eq.symm.trans a) ▸ w))
    · exact pair.proper _ hp _ hq (.inl (.inl adj)) (a.symm.trans (eq.trans b))
  have valid : ∀ {x y}, H.Adj x y → c x ≠ c y := by
    intro x y adj
    rcases fits.2.2 x y adj with h | h
    · exact across _ h.1 _ h.2 adj
    · exact (across _ h.2 _ h.1 adj.symm).symm
  have countA (i) : (A.filter fun x => c x = i) = A.filter fun x => f x = i :=
    filter_congr fun x hx => by rw [onA x hx]
  have countB (i) : (B.filter fun x => c x = i) = B.filter fun x => h x = i :=
    filter_congr fun x hx => by rw [onB x hx]
  refine ⟨Coloring.mk (G := H) c valid, ?_, ?_, ?_⟩
  · intro x
    change c x ∉ ban x
    rcases mem_union.mp (show x ∈ A ∪ B by rw [fits.2.1]; exact mem_univ _) with hx | hx
    · rw [onA _ hx]
      exact left.allowed x hx
    · rw [onB _ hx]
      exact right.allowed x hx
  · intro x y adj
    change c x ≠ c y
    have parts (z) : z ∈ A ∨ z ∈ B :=
      mem_union.mp (show z ∈ A ∪ B by rw [fits.2.1]; exact mem_univ _)
    rcases parts x with hx | hx <;> rcases parts y with hy | hy
    · rw [onA _ hx, onA _ hy]
      exact left.proper _ hx _ hy adj
    · exact (nocross x hx y hy adj).elim
    · exact (nocross y hy x hx (symm x y adj)).elim
    · rw [onB _ hx, onB _ hy]
      exact right.proper _ hx _ hy adj
  · change Coverage A B v S.card c
    refine ⟨fun i => (congrArg card (countA i)).trans_le (left.cap i),
      fun i => (congrArg card (countB i)).trans_le (right.cap i), ?_⟩
    have total : ∑ i, (S.filter fun p => g p = i).card = S.card := by
      simpa using sum_card_fiberwise_eq_card_filter S univ g
    rw [← total]
    apply sum_le_sum
    intro i _
    rw [countA i, countB i]
    exact le_min (left.common i) (right.common i)

/-- The order gap controls the maximum degree of the graph of nonedges.
The bound on k is the required number of shared colors, counted with
multiplicity. -/
theorem color_with_bans (fits : (CoreShape.bipartite A B).fits H)
    (ban : Fin n → Finset (Fin (d + 2))) (large : 100 ≤ d)
    (extra : Fin n → Finset (Fin n)) (symm : ∀ x y, y ∈ extra x → x ∈ extra y)
    (irrf : ∀ x, x ∉ extra x) (nocross : ∀ x ∈ A, ∀ y ∈ B, y ∉ extra x)
    (sparse : ∀ x, ((extra x).card : ℝ) ≤ (d : ℝ) / 100)
    (few : ∀ x, ((ban x).card : ℝ) ≤ (d : ℝ) / 50) {α : ℝ} (thin : α ≤ 1 / 100)
    (maxdeg : ∀ x, H.degree x ≤ d) (degree : ∀ x, (1 - α) * d ≤ (H.degree x : ℝ))
    (gap : d < max A.card B.card) (slack : 10 * α * d ≤ ((max A.card B.card : ℕ) : ℝ) - d)
    {k v : ℕ} (need : 100 * k ≤ 55 * d + max A.card B.card)
    (pos : 0 < v) (order : ((max A.card B.card : ℕ) : ℝ) ≤ (d : ℝ) / 40 * v) :
    ∃ c : H.Coloring (Fin (d + 2)), (∀ x, c x ∉ ban x) ∧
      (∀ x y, y ∈ extra x → c x ≠ c y) ∧ Coverage A B v k c := by
  have hd : 0 < d := by omega
  have dpos : 0 < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨M, ok, many⟩ := large_matching H A B fits hd maxdeg degree thin gap slack
  obtain ⟨U, V, disc, u, w, main⟩ := palettes d
  let reject (p : Fin n × Fin n) := ban p.1 ∪ ban p.2
  have small (p) (_ : p ∈ M) : ((reject p).card : ℝ) ≤ (d : ℝ) / 25 := by
    have le : ((reject p).card : ℝ) ≤ ((ban p.1).card : ℝ) + (ban p.2).card :=
      by exact_mod_cast card_union_le (ban p.1) (ban p.2)
    linarith only [le, few p.1, few p.2]
  have budgetA : (A.card : ℝ) ≤ (d : ℝ) / 40 * v := (Nat.cast_le.mpr (le_max_left _ _)).trans order
  have budgetB : (B.card : ℝ) ≤ (d : ℝ) / 40 * v := (Nat.cast_le.mpr (le_max_right _ _)).trans order
  have size : M.card ≤ A.card := by
    rw [← card_image_iff.mpr ok.first]
    exact card_le_card (image_subset_iff.mpr ok.left)
  have budget := (Nat.cast_le.mpr size).trans budgetA
  have reverse (p q) : conflict H extra p q → conflict H extra q p :=
    Or.imp (joined_symm H p q) (Or.imp (symm _ _) (symm _ _))
  have no (p) (hp : p ∈ M) : ¬ conflict H extra p p := by
    rintro ((h | h) | h | h)
    · exact ok.independent p hp h
    · exact ok.independent p hp h
    · exact irrf _ h
    · exact irrf _ h
  obtain ⟨S, sub, count, g, pair⟩ := greedy M (U ∪ V)ᶜ reject (conflict H extra)
    reverse no pos small (next_conflict H ok hd maxdeg gap.le many need extra sparse)
    (by linarith only [main, dpos]) budget
  have room : (d : ℝ) / 50 + (d : ℝ) / 100 + (d : ℝ) / 40 < ((d / 10 : ℕ) : ℝ) := by
    have floor : (d : ℝ) + 1 ≤ 10 * ((d / 10 : ℕ) : ℝ) + 10 :=
      by exact_mod_cast (show d + 1 ≤ 10 * (d / 10) + 10 by omega)
    linarith only [floor, show (100 : ℝ) ≤ d by exact_mod_cast large]
  have chosen := ok.restrict sub
  obtain ⟨f, left⟩ := fill U chosen.left chosen.first (A := A) (ban := ban) (g := g)
    (fun p hp h => (pair.allowed p hp).2 (mem_union_left _ h))
    (fun p hp h => mem_compl.mp (pair.allowed p hp).1 (mem_union_left _ h)) pair.cap
    pos (fun x _ => few x) extra symm irrf sparse
    (fun p hp q hq h => pair.proper p hp q hq (.inr (.inl h))) (by rwa [u]) budgetA
  obtain ⟨h, right⟩ := fill V chosen.right chosen.second (A := B) (ban := ban) (g := g)
    (fun p hp h => (pair.allowed p hp).2 (mem_union_right _ h))
    (fun p hp h => mem_compl.mp (pair.allowed p hp).1 (mem_union_right _ h)) pair.cap
    pos (fun x _ => few x) extra symm irrf sparse
    (fun p hp q hq h => pair.proper p hp q hq (.inr (.inr h))) (by rwa [w]) budgetB
  rw [← count]
  exact combine H fits disc symm nocross pair left right

end TotalColoring.Paired

import MultiType.PairLabels
import MultiSlot.Realize

/-! Place the designated slots one at a time away from the matched
vertices. Only earlier vertices of the same color contribute forbidden
neighbors for the next designation. -/

namespace MultiTotal.Typed.Pair

open Finset
open scoped Classical
open private slot_names from MultiSlot.Realize

variable {V C : Type} [DecidableEq V] [DecidableEq C] [Fintype C]
    {G : SimpleGraph V} [DecidableRel G.Adj] {bad : V → Finset C}
    {A D : Finset V} {X : C → ℕ} {d t g N : ℕ} {α : ℝ}

private theorem next_vertex (h : PairInput G bad A X d t g N α) (an : 0 ≤ α)
    (pool : D ⊆ A) (size : D.card + t = A.card)
    (S R : Finset V) (sub : R ⊆ A) (few : S.card ≤ ∑ c, X c) (small : R.card ≤ g)
    {c : C} (used : 0 < X c) :
    ∃ x ∈ D, x ∉ S ∧ c ∉ bad x ∧ ∀ y ∈ R, ¬G.Adj x y := by
  let T := R.biUnion (fun y => A.filter (G.Adj y))
  have neighbors : (T.card : ℝ) ≤ g*(α*d) := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum (s := R) (fun y hy => h.degree y (sub hy))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) (by positivity)
  let F := A.filter fun x => c ∈ bad x
  have room : (S ∪ F ∪ T).card < D.card := by
    refine lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le S F) _)) ?_
    have eq : (D.card:ℝ) + t = A.card := by exact_mod_cast size
    have le : (S.card:ℝ) ≤ ((∑ c, X c : ℕ):ℝ) := Nat.cast_le.mpr few
    have lost : (F.card:ℝ) ≤ (d:ℝ)/100 := h.rare c used
    exact_mod_cast (show (S.card:ℝ) + F.card + T.card < D.card by
      linarith only [eq,le,lost,neighbors,h.fit])
  obtain ⟨x,hx,off⟩ := exists_mem_notMem_of_card_lt_card room
  obtain ⟨first,last⟩ := not_or.mp (mt mem_union.mpr off)
  obtain ⟨old,free⟩ := not_or.mp (mt mem_union.mpr first)
  exact ⟨x,hx,old,fun yes => free (mem_filter.mpr ⟨pool hx,yes⟩),
    fun y hy adj => last (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨pool hx,adj.symm⟩⟩)⟩

theorem place [Nonempty C] (h : PairInput G bad A X d t g N α) (an : 0 ≤ α)
    (pool : D ⊆ A) (size : D.card + t = A.card) (cap : ∀ c, X c ≤ g) :
    ∃ S ⊆ D, S.card = (∑ c, X c) ∧ ∃ f, Labels G bad S X f := by
  let k := ∑ c, X c
  obtain ⟨name,count⟩ := slot_names X (m := k) rfl
  let mult (I : Finset (Fin k)) (c : C) := (I.filter fun i => name i = c).card
  have build (I : Finset (Fin k)) :
      ∃ S ⊆ D, S.card = I.card ∧ ∃ f, Labels G bad S (mult I) f := by
    induction I using Finset.induction_on with
    | empty =>
      exact ⟨∅,empty_subset _,rfl,fun _ => Classical.arbitrary C,by constructor <;> simp [mult]⟩
    | @insert i I hi ih =>
      obtain ⟨S,sub,card,f,old⟩ := ih
      let R := S.filter fun x => f x = name i
      have few : S.card ≤ ∑ c, X c := by
        rw [card]
        exact (card_le_univ I).trans_eq (Fintype.card_fin k)
      have small : R.card ≤ g := by
        rw [show R.card = mult I (name i) from old.count _]
        exact (card_le_card (filter_subset_filter _ (subset_univ I))).trans
          ((count _).trans_le (cap _))
      have used : 0 < X (name i) := by
        rw [← count]
        exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
      obtain ⟨x,hx,fresh,safe,away⟩ := next_vertex h an pool size S R
        ((filter_subset _ S).trans (sub.trans pool)) few small used
      let one (c : C) := if name i = c then 1 else 0
      have single : Labels G bad {x} one (fun _ => name i) := by
        constructor
        · simpa using safe
        · simp
        · intro c
          by_cases e : name i = c <;> simp [one,e]
      obtain ⟨u,ok,_,_⟩ := single.glue old (disjoint_singleton_left.mpr fresh)
        (fun v hv y hy adj eq => away y (mem_filter.mpr ⟨hy,eq.symm⟩)
          (mem_singleton.mp hv ▸ adj))
      have tally : mult (insert i I) = fun c => one c + mult I c := by
        funext c
        unfold mult one
        rw [filter_insert]
        split
        · rw [card_insert_of_notMem (fun z => hi (mem_filter.mp z).1),add_comm]
        · rw [zero_add]
      refine ⟨insert x S,insert_subset hx sub,by rw [card_insert_of_notMem fresh,card,
        card_insert_of_notMem hi],u,?_⟩
      rw [tally]
      simpa only [singleton_union] using ok
  have all : mult univ = X := funext count
  simpa only [all,card_univ,Fintype.card_fin,k] using build univ

end MultiTotal.Typed.Pair

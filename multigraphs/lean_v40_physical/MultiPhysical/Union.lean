import MultiRestriction.Data
import MultiBalance.Weights

/-! The matching union on the compressed vertex set. The color and
the kind of edge are part of each name, so private and fresh pairs
can be counted without identifying any parallel copies. -/

namespace MultiTotal.Physical

open Finset Iteration
open scoped Classical
noncomputable section

variable {V E : Type} {t : ℕ}

abbrev Name (M : Fin t → Finset E) (D F : Fin t → Finset (V × V)) :=
  Σ c : Fin t, ↥(M c) ⊕ ↥(D c) ⊕ ↥(F c)

variable (G : Graph V E) (M : Fin t → Finset E) (D F : Fin t → Finset (V × V))
    (nd : ∀ c x y, (x,y) ∈ D c → x ≠ y) (nf : ∀ c x y, (x,y) ∈ F c → x ≠ y)

def graph (nd : ∀ c x y, (x,y) ∈ D c → x ≠ y) (nf : ∀ c x y, (x,y) ∈ F c → x ≠ y) :
    Graph V (Name M D F) where
  a e := Sum.elim (fun a => G.a a.val)
    (Sum.elim (fun a => a.val.1) (fun a => a.val.1)) e.2
  b e := Sum.elim (fun a => G.b a.val)
    (Sum.elim (fun a => a.val.2) (fun a => a.val.2)) e.2
  ne := by
    rintro ⟨c,e | e | e⟩
    · exact G.ne e.val
    · exact nd c _ _ e.property
    · exact nf c _ _ e.property

private def selected {α : Type} (L : Finset α) (p : α → Prop) : Finset ↥L :=
  univ.filter fun e => p e.val

private theorem selected_card {α : Type} (L : Finset α) (p : α → Prop)
    (T : Finset α) (rule : ∀ a, a ∈ T ↔ a ∈ L ∧ p a) :
    (selected L p).card = T.card := by
  refine card_bij (fun a _ => a.val) ?_ (fun _ _ _ _ same => Subtype.ext same) ?_
  · intro a ha
    exact (rule _).mpr ⟨a.property,(mem_filter.mp ha).2⟩
  · intro a ha
    obtain ⟨mem,yes⟩ := (rule a).mp ha
    exact ⟨⟨a,mem⟩,mem_filter.mpr ⟨mem_univ _,yes⟩,rfl⟩

variable [DecidableEq V]

theorem row_card (c : Fin t) (x : V) :
    (((graph G M D F nd nf).star univ x).filter (fun a => a.1 = c)).card =
      (G.star (M c) x).card + (pairStar (D c) x).card + (pairStar (F c) x).card := by
  let touches (a : V × V) := a.1 = x ∨ a.2 = x
  let row := (selected (M c) (G.Inc x)).disjSum
    ((selected (D c) touches).disjSum (selected (F c) touches))
  have mem (e) : e ∈ row ↔ (graph G M D F nd nf).Inc x ⟨c,e⟩ := by
    rcases e with e | e | e <;>
      simp only [row,selected,inl_mem_disjSum,inr_mem_disjSum,mem_filter,mem_univ,true_and] <;>
      rfl
  have same : row.card =
      (((graph G M D F nd nf).star univ x).filter (fun a => a.1 = c)).card := by
    refine card_bij (fun e _ => ⟨c,e⟩) ?_ ?_ ?_
    · intro e he
      exact mem_filter.mpr ⟨Graph.mem_star _ |>.mpr ⟨mem_univ _,(mem e).mp he⟩,rfl⟩
    · exact fun _ _ _ _ eq => eq_of_heq (Sigma.mk.inj eq).2
    · rintro ⟨a,e⟩ he
      obtain ⟨star,eq⟩ := mem_filter.mp he
      change a = c at eq
      subst a
      exact ⟨e,(mem e).mpr ((Graph.mem_star _).mp star).2,rfl⟩
  rw [← same]
  unfold row
  rw [card_disjSum,card_disjSum,add_assoc]
  exact congrArg₂ (· + ·) (selected_card _ _ _ (fun _ => G.mem_star))
    (congrArg₂ (· + ·) (selected_card _ _ _ (fun _ => mem_filter))
      (selected_card _ _ _ (fun _ => mem_filter)))

variable (deg : ∀ c x, (G.star (M c) x).card + (pairStar (D c) x).card +
  (pairStar (F c) x).card ≤ 1)

def paint (deg : ∀ c x, (G.star (M c) x).card + (pairStar (D c) x).card +
    (pairStar (F c) x).card ≤ 1) : (graph G M D F nd nf).Painting (Fin t) where
  color e := e.1
  proper := by
    intro x e a he ha eq
    exact card_le_one.mp ((row_card G M D F nd nf e.1 x).trans_le (deg _ _))
      e (mem_filter.mpr ⟨Graph.mem_star _ |>.mpr ⟨mem_univ _,he⟩,rfl⟩)
      a (mem_filter.mpr ⟨Graph.mem_star _ |>.mpr ⟨mem_univ _,ha⟩,eq.symm⟩)

theorem hit_iff (c : Fin t) (x : V) :
    (paint G M D F nd nf deg).hit c x ↔
      0 < (G.star (M c) x).card + (pairStar (D c) x).card + (pairStar (F c) x).card := by
  rw [← row_card G M D F nd nf,card_pos]
  constructor
  · rintro ⟨e,inc,col⟩
    exact ⟨e,mem_filter.mpr ⟨Graph.mem_star _ |>.mpr ⟨mem_univ _,inc⟩,col⟩⟩
  rintro ⟨e,he⟩
  obtain ⟨he,col⟩ := mem_filter.mp he
  exact ⟨e,((Graph.mem_star _).mp he).2,col⟩

theorem free_sum (S : Finset V) :
    (∑ x ∈ S, ((paint G M D F nd nf deg).freeCount x : ℝ)) =
      Restriction.misses G M D F S := by
  simp only [Graph.Painting.freeCount,card_filter,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,Restriction.misses]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun x _ => ?_
  rw [hit_iff,sub_sub,sub_sub,← add_assoc,← Nat.cast_add,← Nat.cast_add]
  have le := deg c x
  generalize (G.star (M c) x).card + (pairStar (D c) x).card +
    (pairStar (F c) x).card = n at le ⊢
  interval_cases n <;> norm_num

end
end MultiTotal.Physical

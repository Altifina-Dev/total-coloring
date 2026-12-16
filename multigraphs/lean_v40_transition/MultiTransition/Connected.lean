import MultiTransition.Wall
import MultiTotal.Simple
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-! A joined family of at most j cells lies in the ball of radius j
about any one of its members. Both the ball and the number of short
subsets of that ball have bounds independent of the order of the host. -/

namespace MultiTotal.Transition

open Finset Division
open scoped Classical
noncomputable section

variable {V E J : Type} [Fintype V] [Fintype E] [DecidableEq J]
  {G : Graph V E} {p : ℕ} (P : Plan G J p)

/-- The closed neighborhood, ignoring edges to vertices without a cell. -/
private def adjacent (i : J) : Finset J :=
  insert i ((univ.filter fun x => P.cell x = some i).biUnion fun x =>
    (G.star univ x).image fun e => (P.cell (G.other x e)).getD i)

private theorem linked_adjacent {U W : Finset J} (h : linked P U W) :
    ∃ i ∈ U, ∃ l ∈ W, l ∈ adjacent P i := by
  have move {e : E} {x y : V} (inc : G.Inc x e) (other : G.other x e = y)
      (hx : meets P U x) (hy : meets P W y) :
      ∃ i ∈ U, ∃ l ∈ W, l ∈ adjacent P i := by
    obtain ⟨i,hi,cx⟩ := hx
    obtain ⟨l,hl,cy⟩ := hy
    refine ⟨i,hi,l,hl,mem_insert_of_mem (mem_biUnion.mpr
      ⟨x,mem_filter.mpr ⟨mem_univ _,cx⟩,mem_image.mpr
        ⟨e,G.mem_star.mpr ⟨mem_univ _,inc⟩,?_⟩⟩)⟩
    simp [other,cy]
  obtain ⟨e,h|h⟩ := h
  · exact move (e := e) (Or.inl rfl) (by simp [Graph.other]) h.1 h.2
  · exact move (e := e) (Or.inr rfl) (by simp [Graph.other,G.ne e]) h.1 h.2

private def ball (i : J) : ℕ → Finset J
  | 0 => {i}
  | n+1 => (ball i n).biUnion (adjacent P)

private theorem joined_ball {I : Finset J} {i : J} (hi : i ∈ I) (h : Joined P I)
    {j : ℕ} (short : I.card ≤ j) : I ⊆ ball P i j := by
  have growth (n : ℕ) : I ⊆ ball P i n ∨ n < (I ∩ ball P i n).card := by
    induction n with
    | zero =>
      exact .inr (card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,by simp [ball]⟩⟩)
    | succ n ih =>
      have inc : ball P i n ⊆ ball P i (n+1) := by
        intro a ha
        rw [ball]
        exact mem_biUnion.mpr ⟨a,ha,mem_insert_self _ _⟩
      by_cases sub : I ⊆ ball P i n
      · exact .inl (sub.trans inc)
      let U := I ∩ ball P i n
      have pos : n < U.card := ih.resolve_left sub
      have non : (I \ U).Nonempty :=
        sdiff_nonempty.mpr fun hsub => sub (hsub.trans inter_subset_right)
      have link := h U (I \ U) (card_pos.mp (Nat.zero_le n |>.trans_lt pos))
        non sdiff_disjoint.symm (union_sdiff_of_subset inter_subset_left)
      obtain ⟨a,ha,b,hb,hit⟩ := linked_adjacent P link
      have larger : U ⊂ I ∩ ball P i (n+1) := by
        refine (ssubset_iff_of_subset (inter_subset_inter (Subset.refl _) inc)).mpr
          ⟨b,mem_inter.mpr ⟨(mem_sdiff.mp hb).1,?_⟩,(mem_sdiff.mp hb).2⟩
        rw [ball]
        exact mem_biUnion.mpr ⟨a,(mem_inter.mp ha).2,hit⟩
      exact .inr (lt_of_le_of_lt pos (card_lt_card larger))
  exact (growth j).resolve_right (not_lt.mpr ((card_le_card inter_subset_left).trans short))

variable {d : ℕ}

private theorem adjacent_card (big : 2 ≤ d)
    (size : ∀ i, (univ.filter fun x => P.cell x = some i).card ≤ d^3)
    (deg : ∀ i x, P.cell x = some i → G.deg x ≤ 2*d) (i : J) :
    (adjacent P i).card ≤ d^6 := by
  have base : 2*d ≤ d^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ big
  have cost : d^5 + 1 ≤ d^6 := by
    rw [pow_succ d 5]
    have dp : 0 < d := by omega
    have := Nat.mul_le_mul_left (d^5) big
    have := pow_pos dp 5
    omega
  unfold adjacent
  refine (card_insert_le _ _).trans ((Nat.add_le_add_right ?_ 1).trans cost)
  refine card_biUnion_le.trans ((sum_le_sum
    (fun x hx => card_image_le.trans ((deg i x (mem_filter.mp hx).2).trans base))).trans ?_)
  rw [sum_const,smul_eq_mul,show 5 = 3+2 by rfl,pow_add]
  exact Nat.mul_le_mul_right _ (size i)

private theorem ball_card (big : 2 ≤ d)
    (size : ∀ i, (univ.filter fun x => P.cell x = some i).card ≤ d^3)
    (deg : ∀ i x, P.cell x = some i → G.deg x ≤ 2*d) (i : J) (j : ℕ) :
    (ball P i j).card ≤ d^(6*j) := by
  induction j with
  | zero => simp [ball]
  | succ j ih =>
    rw [ball]
    refine card_biUnion_le.trans ((sum_le_sum
      (fun a _ => adjacent_card P big size deg a)).trans ?_)
    rw [sum_const,smul_eq_mul,Nat.mul_succ,pow_add]
    exact Nat.mul_le_mul_right _ ih

private theorem joined_bound (big : 2 ≤ d)
    (size : ∀ i, (univ.filter fun x => P.cell x = some i).card ≤ d^3)
    (deg : ∀ i x, P.cell x = some i → G.deg x ≤ 2*d) (j : ℕ)
    (L : Finset (Finset J)) (i : J)
    (ok : ∀ I ∈ L, I.card ≤ j ∧ i ∈ I ∧ Joined P I) :
    L.card ≤ d^(6*j*j+j) := by
  let S := ball P i j
  have sub : L ⊆ (range (j+1)).biUnion fun k => S.powersetCard k := by
    intro I hI
    obtain ⟨short,hi,h⟩ := ok I hI
    exact mem_biUnion.mpr ⟨I.card,mem_range.mpr (Nat.lt_succ_of_le short),
      mem_powersetCard.mpr ⟨joined_ball P hi h short,rfl⟩⟩
  have one (k : ℕ) (hk : k ∈ range (j+1)) :
      (S.powersetCard k).card ≤ d^(6*j*j) := by
    rw [card_powersetCard,pow_mul d (6*j) j]
    have dp : 0 < d := by omega
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (ball_card P big size deg i j) k).trans
      (Nat.pow_le_pow_right (pow_pos dp _) (Nat.lt_succ_iff.mp (mem_range.mp hk))))
  have many (n : ℕ) : n+1 ≤ d^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have := Nat.mul_le_mul_left (d^n) big
      omega
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum one).trans ?_))
  rw [sum_const,smul_eq_mul,card_range,mul_comm,pow_add d (6*j*j) j]
  exact Nat.mul_le_mul_left _ (many j)

theorem joined_count [Fintype J] (big : 2 ≤ d)
    (size : ∀ i, (univ.filter fun x => P.cell x = some i).card ≤ d^3)
    (deg : ∀ i x, P.cell x = some i → G.deg x ≤ 2*d) (j : ℕ) (i : J) :
    (univ.filter fun I : Finset J => I.card ≤ j ∧ i ∈ I ∧ Joined P I).card ≤
      d^(6*j*j+j) :=
  joined_bound P big size deg j _ i fun _ hI => (mem_filter.mp hI).2

theorem joined_load (big : 2 ≤ d)
    (size : ∀ i, (univ.filter fun x => P.cell x = some i).card ≤ d^3)
    (deg : ∀ i x, P.cell x = some i → G.deg x ≤ 2*d) (j : ℕ)
    (L : Finset (Finset J)) (ok : ∀ I ∈ L, I.card ≤ j ∧ Joined P I) (i : J) :
    (L.filter fun I => i ∈ I).card ≤ d^(6*j*j+j) := by
  refine joined_bound P big size deg j _ i ?_
  intro I hI
  obtain ⟨h,hi⟩ := mem_filter.mp hI
  exact ⟨(ok I h).1,hi,(ok I h).2⟩

end
end MultiTotal.Transition

import MultiType.PairLabels
import MultiSlot.UnusedPalette

/-!
# Unused slots for a bipartite core of prescribed type

The colors on the last vertices of one side supply the bounded
subfamily for Hall's theorem on the opposite side. The two assignments
give equal support sizes in every color by the signed omission identity.
-/

namespace MultiTotal.Typed

open Finset
open scoped Classical

variable {V E C : Type} [Fintype C] [DecidableEq C] {G : Graph V E}
    {d t g N : ℕ} {α η : ℝ} {R : Finset E}

omit [DecidableEq C] in
private theorem remaining {m : ℕ} {X u : C → ℕ}
    (fit : (t:ℝ) + ((∑ c, X c : ℕ):ℝ) + 0.15*d ≤ m)
    (extra : (∑ c, u c) = m - t - ∑ c, X c) :
    t + (∑ c, X c) ≤ m ∧ 0.15*d ≤ ∑ c, (u c:ℝ) := by
  have enough : t + (∑ c, X c) ≤ m := by
    exact_mod_cast ((le_add_of_nonneg_right (by positivity : 0 ≤ 0.15*(d:ℝ))).trans fit)
  refine ⟨enough,?_⟩
  rw [← Nat.cast_sum,extra,Nat.sub_sub,Nat.cast_sub enough,Nat.cast_add]
  linarith only [fit]

variable [Nonempty C]

private theorem one_unused (P : (G.spanning R).Painting C) (S : Finset V)
    (f : V → C) (U T : C → ℕ) (total : (∑ c, U c) = S.card)
    (sub : ∀ c, T c ≤ U c) (few : ∀ c, T c ≤ 40*(N+2))
    (many : 0.15*d ≤ ∑ c, (T c:ℝ))
    (vertex : ∀ c, (S.filter fun x => f x = c).card ≤ g+40*(N+2)+1)
    (unused : ∀ c, U c ≤ g+40*(N+2))
    (degree : ∀ x ∈ S, ((G.star R x).card:ℝ) ≤ α*d)
    (cov : ∀ c, (P.coverage S c:ℝ) ≤ η*d)
    (room : η*d + g + 40*((N:ℝ)+2) + 1 + (40*((N:ℝ)+2))*(α*d+1) ≤ 0.15*d) :
    ∃ q : V → C, (∀ x ∈ S, ¬P.hit (q x) x ∧ f x ≠ q x) ∧
      (∀ c, (S.filter fun x => q x = c).card = U c) ∧
      ∀ c, ((P.coverage S c + (S.filter fun x => f x = c).card + U c : ℕ):ℝ) ≤
        η*d + 2*g + 80*((N:ℝ)+2) + 1 := by
  have col (c : C) : (P.coverage S c:ℝ) + (S.filter fun x => f x = c).card ≤
      η*d + g + 40*((N:ℝ)+2) + 1 := by
    have le := (Nat.cast_le (α := ℝ)).mpr (vertex c)
    push_cast at le
    linarith only [le,cov c]
  obtain ⟨q,ok,count⟩ := Slots.assign_unused P S f U (k := 40*(N+2)) total degree col
    ⟨T,sub,few,by push_cast; exact room.trans many⟩
  refine ⟨q,ok,count,fun c => ?_⟩
  have le := (Nat.cast_le (α := ℝ)).mpr (unused c)
  push_cast at le ⊢
  linarith only [le,col c]

variable [DecidableEq V] {A B : Finset V} {s : C → ℤ} {F H : Finset C}
    {X Y W u v : C → ℕ} {f : V → C} {bad : V → Finset C}

set_option maxHeartbeats 1500000 in
theorem pair_unused (G : Graph V E) {R : Finset E} (P : (G.spanning R).Painting C)
    (A B : Finset V)
    (sel : Designation (P.offset A B ((A.card:ℤ)-B.card)) F H A.card B.card g X Y t)
    (cap : ∀ c, (P.offset A B ((A.card:ℤ)-B.card) c).natAbs ≤ g)
    (labels : PairLabels G.underlying bad A B X Y t N f W u v)
    (apart : Disjoint A B) (free : ∀ x ∈ A ∪ B, ¬P.hit (f x) x)
    (degree : ∀ x ∈ A ∪ B, ((G.star R x).card:ℝ) ≤ α*d)
    (covA : ∀ c, (P.coverage A c:ℝ) ≤ η*d) (covB : ∀ c, (P.coverage B c:ℝ) ≤ η*d)
    (fitA : (t:ℝ) + ((∑ c, X c : ℕ):ℝ) + 0.15*d ≤ A.card)
    (fitB : (t:ℝ) + ((∑ c, Y c : ℕ):ℝ) + 0.15*d ≤ B.card)
    (room : η*d + g + 40*((N:ℝ)+2) + 1 + (40*((N:ℝ)+2))*(α*d+1) ≤ 0.15*d) :
    ∃ q : V → C, (∀ x ∈ A ∪ B, ¬P.hit (q x) x ∧ f x ≠ q x) ∧
      (∀ c, (A.filter fun x => c ∈ Slots.palette P f q x).card =
        (B.filter fun x => c ∈ Slots.palette P f q x).card) ∧
      ∀ S ∈ ({A,B} : Finset (Finset V)), ∀ c,
        ((P.coverage S c + (S.filter fun x => f x = c).card +
          (S.filter fun x => q x = c).card : ℕ):ℝ) ≤ η*d + 2*g + 80*((N:ℝ)+2) + 1 := by
  obtain ⟨fa,ma⟩ := remaining fitA labels.extraA
  obtain ⟨fb,mb⟩ := remaining fitB labels.extraB
  obtain ⟨ta,tb⟩ := sel.unused_totals u v fa fb labels.extraA labels.extraB
  have cost := sel.omitted W u v cap labels.cap labels.capA labels.capB
  obtain ⟨l,ol,cl,bl⟩ := one_unused P A f _ v ta (fun _ => Nat.le_add_left _ _)
    labels.capB mb (fun c => (labels.countA c).trans_le (cost c).1)
    (fun c => (cost c).2.2.1) (fun x hx => degree x (mem_union_left _ hx)) covA room
  obtain ⟨r,orr,cr,br⟩ := one_unused P B f _ u tb (fun _ => Nat.le_add_left _ _)
    labels.capA ma (fun c => (labels.countB c).trans_le (cost c).2.1)
    (fun c => (cost c).2.2.2) (fun x hx => degree x (mem_union_right _ hx)) covB room
  let q x := if x ∈ A then l x else r x
  have qa (x) (hx : x ∈ A) : q x = l x := ite_eq_left hx
  have qb (x) (hx : x ∈ B) : q x = r x := ite_eq_right (fun h => disjoint_left.mp apart h hx)
  have va (x) (hx : x ∈ A) : ¬P.hit (q x) x ∧ f x ≠ q x := by rw [qa x hx]; exact ol x hx
  have vb (x) (hx : x ∈ B) : ¬P.hit (q x) x ∧ f x ≠ q x := by rw [qb x hx]; exact orr x hx
  have ca (c : C) : (A.filter fun x => q x = c) = A.filter fun x => l x = c :=
    filter_congr fun x hx => by rw [qa x hx]
  have cb (c : C) : (B.filter fun x => q x = c) = B.filter fun x => r x = c :=
    filter_congr fun x hx => by rw [qb x hx]
  refine ⟨q,fun x hx => (mem_union.mp hx).elim (va x) (vb x),?_,?_⟩
  · intro c
    rw [Slots.support_palette P A f q (fun x hx => free x (mem_union_left _ hx)) va,
      Slots.support_palette P B f q (fun x hx => free x (mem_union_right _ hx)) vb,
      ca,cb,cl,cr,labels.countA,labels.countB]
    have eq := sel.balance W u v c
    simp only [Graph.Painting.offset] at eq ⊢
    omega
  · intro S hs c
    rcases mem_insert.mp hs with rfl | hs
    · rw [ca,cl]
      exact bl c
    · rw [mem_singleton.mp hs,cb,cr]
      exact br c

end MultiTotal.Typed

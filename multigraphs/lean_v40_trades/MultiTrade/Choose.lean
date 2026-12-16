import MultiTotal.Balance

/-!
# Choosing disjoint exchanges at a single center

Only zero discrepancies can be used. The left color of a new pair
is chosen first, so the bound for incompatible partners is needed
only on the right. The permutation is extended by one transposition
on two previously fixed colors.
-/

namespace MultiTotal.Trade

open Finset
open scoped Classical

variable {L : Type} [DecidableEq L]

structure Chosen (C D : Finset L) (Bad : L → L → Prop) (s : L → ℤ)
    (k : ℕ) (P Q : Finset L) (σ : L ≃ L) : Prop where
  first : P ⊆ C
  second : Q ⊆ D
  sizeP : P.card = k
  sizeQ : Q.card = k
  zero : ∀ l ∈ P ∪ Q, s l = 0
  inv : Function.Involutive σ
  left : ∀ l ∈ P, σ l ∈ Q
  right : ∀ l ∈ Q, σ l ∈ P
  fixed : ∀ l, l ∉ P → l ∉ Q → σ l = l
  good : ∀ l ∈ P, ¬Bad l (σ l)

private theorem Chosen.extend {C D P Q : Finset L} {Bad : L → L → Prop} {s : L → ℤ}
    {k : ℕ} {σ : L ≃ L} (h : Chosen C D Bad s k P Q σ) (dis : Disjoint C D)
    {c d : L} (hc : c ∈ C) (hd : d ∈ D) (cp : c ∉ P) (dq : d ∉ Q)
    (zc : s c = 0) (zd : s d = 0) (ok : ¬Bad c d) :
    ∃ τ : L ≃ L, Chosen C D Bad s (k+1) (insert c P) (insert d Q) τ := by
  have cq : c ∉ Q := fun mem => disjoint_left.mp dis hc (h.second mem)
  have dp : d ∉ P := fun mem => disjoint_left.mp dis (h.first mem) hd
  have fc := h.fixed c cp cq
  have fd := h.fixed d dp dq
  let τ := (Equiv.swap c d).trans σ
  have tc : τ c = d := by simp [τ,fd]
  have td : τ d = c := by simp [τ,fc]
  have stay (l : L) (lc : l ≠ c) (ld : l ≠ d) : τ l = σ l :=
    congrArg σ (Equiv.swap_apply_of_ne_of_ne lc ld)
  have onP (l) (hl : l ∈ P) : τ l = σ l :=
    stay l (fun eq => cp (eq ▸ hl)) (fun eq => dp (eq ▸ hl))
  have onQ (l) (hl : l ∈ Q) : τ l = σ l :=
    stay l (fun eq => cq (eq ▸ hl)) (fun eq => dq (eq ▸ hl))
  refine ⟨τ,insert_subset hc h.first,insert_subset hd h.second,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem cp,h.sizeP]
  · rw [card_insert_of_notMem dq,h.sizeQ]
  · intro l hl
    rcases mem_union.mp hl with a | b
    · rcases mem_insert.mp a with rfl | m
      · exact zc
      · exact h.zero _ (mem_union_left _ m)
    · rcases mem_insert.mp b with rfl | m
      · exact zd
      · exact h.zero _ (mem_union_right _ m)
  · intro l
    by_cases lc : l = c
    · rw [lc,tc,td]
    by_cases ld : l = d
    · rw [ld,td,tc]
    rw [stay l lc ld,stay (σ l) (by rwa [← fc,σ.injective.ne_iff])
      (by rwa [← fd,σ.injective.ne_iff]),h.inv l]
  · intro l hl
    rcases mem_insert.mp hl with rfl | m
    · rw [tc]; exact mem_insert_self _ _
    · rw [onP _ m]; exact mem_insert_of_mem (h.left _ m)
  · intro l hl
    rcases mem_insert.mp hl with rfl | m
    · rw [td]; exact mem_insert_self _ _
    · rw [onQ _ m]; exact mem_insert_of_mem (h.right _ m)
  · intro l a b
    have lc : l ≠ c := fun eq => a (mem_insert.mpr (.inl eq))
    have ld : l ≠ d := fun eq => b (mem_insert.mpr (.inl eq))
    exact (stay l lc ld).trans (h.fixed _ (fun h => a (mem_insert_of_mem h))
      (fun h => b (mem_insert_of_mem h)))
  · intro l hl
    rcases mem_insert.mp hl with rfl | m
    · rwa [tc]
    · rw [onP _ m]; exact h.good _ m

theorem choose_pairs (C D : Finset L) (Bad : L → L → Prop) (s : L → ℤ)
    {a b k : ℕ} (dis : Disjoint C D)
    (nz : ((C ∪ D).filter fun l => s l ≠ 0).card ≤ a)
    (limit : ∀ c ∈ C, (D.filter (Bad c)).card ≤ b)
    (left : a+k ≤ C.card) (right : a+b+k ≤ D.card) :
    ∃ (P Q : Finset L) (σ : L ≃ L), Chosen C D Bad s k P Q σ := by
  induction k with
  | zero =>
    exact ⟨∅,∅,Equiv.refl _,empty_subset _,empty_subset _,rfl,rfl,by simp,
      fun _ => rfl,by simp,by simp,fun _ _ _ => rfl,by simp⟩
  | succ k ih =>
    obtain ⟨P,Q,σ,h⟩ := ih (by omega) (by omega)
    let N := (C ∪ D).filter fun l => s l ≠ 0
    have n : N.card ≤ a := nz
    have space : (N ∪ P).card < C.card := by
      have := card_union_le N P
      have := h.sizeP
      omega
    obtain ⟨c,hc,fresh⟩ := exists_mem_notMem_of_card_lt_card space
    have room : (N ∪ D.filter (Bad c) ∪ Q).card < D.card := by
      have := card_union_le N (D.filter (Bad c))
      have := card_union_le (N ∪ D.filter (Bad c)) Q
      have := limit c hc
      have := h.sizeQ
      omega
    obtain ⟨d,hd,free⟩ := exists_mem_notMem_of_card_lt_card room
    have zc : s c = 0 := by_contra fun ne =>
      fresh (mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ hc,ne⟩))
    have zd : s d = 0 := by_contra fun ne =>
      free (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ hd,ne⟩)))
    have good : ¬Bad c d := fun bad =>
      free (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hd,bad⟩)))
    exact ⟨_,_,h.extend dis hc hd (fun cp => fresh (mem_union_right _ cp))
      (fun dq => free (mem_union_right _ dq)) zc zd good⟩

end MultiTotal.Trade

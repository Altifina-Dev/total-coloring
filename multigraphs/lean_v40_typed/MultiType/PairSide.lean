import MultiType.PairSelect
import MultiType.PairGreedy

/-!
# The three regions of one side

The designated vertices, matched endpoints and remaining vertices
use disjoint colors within a side. We record the source of each color
to check the edges to the other side.
-/

namespace MultiTotal.Typed.Pair

open Finset
open scoped Classical

variable {V C : Type} [DecidableEq C] {G : SimpleGraph V} {bad : V → Finset C}
    {A : Finset V} {X : C → ℕ} {d t g N : ℕ} {α : ℝ}

def copies (w : Fin t → C) (c : C) := (univ.filter fun i => w i = c).card

theorem copies_le {w : Fin t → C} (inj : Function.Injective w) (c : C) :
    copies w c ≤ 1 :=
  card_le_one.mpr fun _ hi _ hj => inj ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem no_copy {w : Fin t → C} {c : C} (off : ∀ i, w i ≠ c) : copies w c = 0 := by
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi => ?_)
  exact off i (mem_filter.mp hi).2

variable [Nonempty C] [DecidableEq V]

omit [DecidableEq V] in
private theorem endpoints (G : SimpleGraph V) (a : Fin t ↪ ↥A) (w : Fin t → C)
    (inj : Function.Injective w) (free : ∀ i, w i ∉ bad (a i).val) :
    ∃ T ⊆ A, T.card = t ∧ ∃ f, Labels G bad T (copies w) f ∧
      ∀ x ∈ T, ∃ i, (a i).val = x ∧ f x = w i := by
  let e : Fin t ↪ V := a.trans (Function.Embedding.subtype (· ∈ A))
  let f := Function.extend e w (fun _ => Classical.arbitrary C)
  have old (i) : f (e i) = w i := e.injective.extend_apply w _ i
  refine ⟨univ.map e,?_,by rw [card_map,card_univ,Fintype.card_fin],f,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (a i).property
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    rw [old]
    exact free i
  · intro x hx y hy adj same
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    rw [old,old] at same
    exact adj.ne (congrArg e (inj same))
  · intro c
    rw [filter_map,card_map,copies]
    exact congrArg Finset.card (filter_congr fun i _ => by simp only [Function.comp_apply,old])
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact ⟨i,rfl,old i⟩

variable [Fintype C]

structure Side (G : SimpleGraph V) (bad : V → Finset C) (A : Finset V)
    (a : Fin t ↪ ↥A) (w : Fin t → C) (X : C → ℕ) (T : Finset C)
    (N : ℕ) (f : V → C) (u : C → ℕ) : Prop where
  all : Labels G bad A (fun c => X c + copies w c + u c) f
  source : ∀ x ∈ A, 0 < X (f x) ∨ (∃ i, (a i).val = x ∧ f x = w i) ∨ f x ∈ T
  cap : ∀ c, u c ≤ 40*(N+2)
  total : ∑ c, u c = A.card - t - ∑ c, X c

variable [DecidableRel G.Adj]

theorem side (h : PairInput G bad A X d t g N α) (an : 0 ≤ α) (cap : ∀ c, X c ≤ g)
    (a : Fin t ↪ ↥A) (w : Fin t → C) (inj : Function.Injective w)
    (free : ∀ i, w i ∉ bad (a i).val) (zero : ∀ i, X (w i) = 0)
    (T : Finset C) (size : T.card = d/6) (avoid : ∀ c ∈ T, X c = 0)
    (off : ∀ i, w i ∉ T) (room : 2*α*d + α*d + (d:ℝ)/40 < ((d/6:ℕ):ℝ)) :
    ∃ f u, Side G bad A a w X T N f u := by
  obtain ⟨P,subP,countP,r,matched,atP⟩ := endpoints G a w inj free
  have count : (A \ P).card + t = A.card := by
    rw [← countP,card_sdiff_of_subset subP,Nat.sub_add_cancel (card_le_card subP)]
  obtain ⟨S,subS,countS,l,initial⟩ := place h an sdiff_subset count cap
  have apart : Disjoint S P := disjoint_left.mpr fun _ h => (mem_sdiff.mp (subS h)).2
  obtain ⟨f,lr,atS,atR⟩ := initial.combine matched apart (fun c => by
    by_cases hc : X c = 0
    · exact .inl hc
    exact .inr (no_copy fun i eq => hc (eq ▸ zero i)))
  have sub : S ∪ P ⊆ A := union_subset (subS.trans sdiff_subset) subP
  let D := A \ (S ∪ P)
  obtain ⟨k,u,last,inT,high,total⟩ := fill h (show D ⊆ A from sdiff_subset) T size room
  have dis : Disjoint (S ∪ P) D := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  obtain ⟨q,all,first,final⟩ := lr.glue last dis (fun x hx y hy _ same => by
    have mem : f x ∈ T := same.symm ▸ inT y hy
    have no : copies w (f x) = 0 := no_copy fun i eq => off i (eq.symm ▸ mem)
    have pos : 0 < X (f x) + copies w (f x) := lr.positive hx
    rw [avoid _ mem,no] at pos
    omega)
  have whole : (S ∪ P) ∪ D = A := union_sdiff_of_subset sub
  rw [whole] at all
  refine ⟨q,u,all,?_,high,?_⟩
  · intro x hx
    rw [← whole] at hx
    rcases mem_union.mp hx with firstPart | endPart
    · rw [first x firstPart]
      rcases mem_union.mp firstPart with left | right
      · rw [atS x left]
        exact .inl (initial.positive left)
      · rw [atR x right]
        exact .inr (.inl (atP x right))
    · rw [final x endPart]
      exact .inr (.inr (inT x endPart))
  · rw [total,show D.card = A.card - (S ∪ P).card from card_sdiff_of_subset sub,
      card_union_of_disjoint apart,countS,countP]
    omega

end MultiTotal.Typed.Pair

import MultiType.Pair

/-! The matching and the designated vertices use a scaled degree
parameter. The two remaining palettes keep their original size and
their multiplicity bound. -/

namespace MultiTotal.FixedColor.Bip

open Finset Typed Typed.Pair
open scoped Classical
open private capped from MultiType.PairGreedy
open private endpoints from MultiType.PairSide
open private separate from MultiType.Pair

variable {V C : Type} [DecidableEq V] [DecidableEq C] [Fintype C]
    {d t g N D₀ Q : ℕ} {α : ℝ} {s : C → ℤ} {F H : Finset C} {X Y : C → ℕ}

section

variable [Nonempty C] {G : SimpleGraph V} [DecidableRel G.Adj]
    {bad : V → Finset C} {A : Finset V}

private theorem fill_scaled (h : PairInput G bad A X D₀ t g Q α)
    (ceiling : (A.card:ℝ) ≤ ((N:ℝ)+2)*d) {D : Finset V} (sub : D ⊆ A)
    (T : Finset C) (size : T.card = d/6)
    (room : 2*α*D₀ + α*D₀ + (d:ℝ)/40 < ((d/6:ℕ):ℝ)) :
    ∃ (f : V → C) (u : C → ℕ), Labels G bad D u f ∧ (∀ x ∈ D, f x ∈ T) ∧
      (∀ c, u c ≤ 40*(N+2)) ∧ ∑ c, u c = D.card := by
  have large : (D.card:ℝ) ≤ (d:ℝ)/40*((40*(N+2):ℕ):ℝ) := by
    refine (Nat.cast_le.mpr (card_le_card sub)).trans (ceiling.trans_eq ?_)
    push_cast
    ring
  obtain ⟨f,ok⟩ := capped G D T bad (v := 40*(N+2)) (by omega)
    (fun x hx => h.banned x (sub hx))
    (fun x hx => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans
      (h.degree x (sub hx))) (by rwa [size]) large
  refine ⟨f,fun c => (D.filter fun x => f x = c).card,
    ⟨fun x hx => (ok.allowed _ hx).2,ok.proper,fun _ => rfl⟩,
    fun x hx => (ok.allowed _ hx).1,ok.cap,?_⟩
  simpa using sum_card_fiberwise_eq_card_filter D univ f

private theorem side_scaled (h : PairInput G bad A X D₀ t g Q α)
    (ceiling : (A.card:ℝ) ≤ ((N:ℝ)+2)*d) (an : 0 ≤ α) (cap : ∀ c, X c ≤ g)
    (a : Fin t ↪ ↥A) (w : Fin t → C) (inj : Function.Injective w)
    (free : ∀ i, w i ∉ bad (a i).val) (zero : ∀ i, X (w i) = 0)
    (T : Finset C) (size : T.card = d/6) (avoid : ∀ c ∈ T, X c = 0)
    (off : ∀ i, w i ∉ T) (room : 2*α*D₀ + α*D₀ + (d:ℝ)/40 < ((d/6:ℕ):ℝ)) :
    ∃ f u, Pair.Side G bad A a w X T N f u := by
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
  obtain ⟨k,u,last,inT,high,total⟩ := fill_scaled h ceiling (show D ⊆ A from sdiff_subset) T size room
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

end

set_option maxHeartbeats 1500000 in
theorem labels (G : SimpleGraph V) [DecidableRel G.Adj]
    (bad : V → Finset C) (A B : Finset V)
    (sel : Designation s F H A.card B.card g X Y t)
    (cap : ∀ c, (s c).natAbs ≤ g)
    (left : PairInput G bad A X D₀ t g Q α) (right : PairInput G bad B Y D₀ t g Q α)
    (sizeA : (A.card:ℝ) ≤ ((N:ℝ)+2)*d) (sizeB : (B.card:ℝ) ≤ ((N:ℝ)+2)*d)
    (apart : Disjoint A B) (a : Fin t ↪ ↥A) (b : Fin t ↪ ↥B)
    (nonedge : ∀ i, ¬ G.Adj (a i).val (b i).val)
    (card : Fintype.card C = d+2) (an : 0 ≤ α)
    (pairRoom : (Fintype.card C:ℝ)/2 + 1 + t + 4*α*D₀ < Fintype.card C)
    (palette : (Fintype.card C:ℝ)/2 + 1 + t + 2*((d/6:ℕ):ℝ) ≤ Fintype.card C)
    (fillRoom : 2*α*D₀ + α*D₀ + (d:ℝ)/40 < ((d/6:ℕ):ℝ)) :
    ∃ (f : V → C) (W u v : C → ℕ), PairLabels G bad A B X Y t N f W u v := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w,inj,diff,freeA,freeB⟩ := Pair.pair_colors left right a b sel.colors pairRoom
  obtain ⟨T,U,ct,cu,dis,clear,unused⟩ := Pair.palettes w sel.colors palette
  have zero (c : C) (off : c ∉ selected X Y) : X c = 0 ∧ Y c = 0 := by
    simp only [selected,mem_filter,mem_univ,true_and] at off
    omega
  have ca (c) : X c ≤ g := by have := cap c; have := sel.left c; omega
  have cb (c) : Y c ≤ g := by have := cap c; have := sel.right c; omega
  obtain ⟨f,u,l⟩ := side_scaled left sizeA an ca a w inj freeA
    (fun i => (zero _ (diff i)).1) T ct (fun c hc => (zero _ (clear c (mem_union_left _ hc))).1)
    (fun i mem => unused i (mem_union_left _ mem)) fillRoom
  obtain ⟨k,v,r⟩ := side_scaled right sizeB an cb b w inj freeB
    (fun i => (zero _ (diff i)).2) U cu (fun c hc => (zero _ (clear c (mem_union_right _ hc))).2)
    (fun i mem => unused i (mem_union_right _ mem)) fillRoom
  have cross := separate l r sel.apart nonedge inj (fun i => zero _ (diff i)) dis
    (fun c hc => zero _ (clear c hc)) unused
  obtain ⟨q,ok,qa,qb⟩ := l.all.glue r.all apart cross
  refine ⟨q,Pair.copies w,u,v,ok.allowed,ok.proper,
    (l.all.same qa).count,(r.all.same qb).count,?_,Pair.copies_le inj,
    l.total,r.total,l.cap,r.cap⟩
  simpa [Pair.copies] using sum_card_fiberwise_eq_card_filter univ univ w

end MultiTotal.FixedColor.Bip

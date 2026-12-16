import MultiType.PairLabels

/-! The capped greedy coloring of v66 gives both the distinct labels
of the matched pairs and the bounded multiplicities of the last step. -/

namespace MultiTotal.Typed.Pair

open Finset TotalColoring.Paired
open scoped Classical

variable {V C : Type} [DecidableEq V] [DecidableEq C] [Fintype C]
    {G : SimpleGraph V} [DecidableRel G.Adj] {bad : V → Finset C}
    {A B : Finset V} {X Y : C → ℕ} {d t g N : ℕ} {α : ℝ}

section Greedy

variable [Nonempty C]

private theorem capped (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (T : Finset C) (ban : V → Finset C) {v : ℕ} (pos : 0 < v) {w h z : ℝ}
    (few : ∀ x ∈ D, ((ban x).card:ℝ) ≤ w)
    (degree : ∀ x ∈ D, ((D.filter (G.Adj x)).card:ℝ) ≤ h)
    (room : w + h + z < T.card) (budget : (D.card:ℝ) ≤ z*v) :
    ∃ f : V → C, Good D T ban G.Adj v f := by
  obtain ⟨S,sub,card,f,good⟩ := greedy D T ban G.Adj (fun _ _ => SimpleGraph.Adj.symm)
    (fun x _ => G.loopless.irrefl x) (k := D.card) pos few (h := h)
    (fun S sub few => by
      obtain ⟨x,hx,off⟩ := exists_mem_notMem_of_card_lt_card few
      exact ⟨x,mem_sdiff.mpr ⟨hx,off⟩,
        (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans (degree _ hx)⟩)
    room budget
  rw [eq_of_subset_of_card_le sub card.ge] at good
  exact ⟨f,good⟩

theorem fill (h : PairInput G bad A X d t g N α) {D : Finset V} (sub : D ⊆ A)
    (T : Finset C) (size : T.card = d/6)
    (room : 2*α*d + α*d + (d:ℝ)/40 < ((d/6:ℕ):ℝ)) :
    ∃ (f : V → C) (u : C → ℕ), Labels G bad D u f ∧ (∀ x ∈ D, f x ∈ T) ∧
      (∀ c, u c ≤ 40*(N+2)) ∧ ∑ c, u c = D.card := by
  have large : (D.card:ℝ) ≤ (d:ℝ)/40*((40*(N+2):ℕ):ℝ) := by
    refine (Nat.cast_le.mpr (card_le_card sub)).trans (h.size.trans_eq ?_)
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

omit [DecidableEq V] in
theorem pair_colors (left : PairInput G bad A X d t g N α)
    (right : PairInput G bad B Y d t g N α) (a : Fin t ↪ ↥A) (b : Fin t ↪ ↥B)
    (few : 2*(selected X Y).card ≤ Fintype.card C+2)
    (room : (Fintype.card C:ℝ)/2 + 1 + t + 4*α*d < Fintype.card C) :
    ∃ w : Fin t → C, Function.Injective w ∧ (∀ i, w i ∉ selected X Y) ∧
      (∀ i, w i ∉ bad (a i).val) ∧ ∀ i, w i ∉ bad (b i).val := by
  let ban (i : Fin t) := bad (a i).val ∪ bad (b i).val
  have cost (i : Fin t) (_ : i ∈ (univ : Finset (Fin t))) : ((ban i).card:ℝ) ≤ 4*α*d := by
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    linarith only [left.banned _ (a i).property,right.banned _ (b i).property]
  have pay : 4*α*d + 0 + (t:ℝ) < ((selected X Y)ᶜ.card:ℝ) := by
    have low : 2*((selected X Y).card:ℝ) ≤ Fintype.card C+2 := by exact_mod_cast few
    rw [card_compl,Nat.cast_sub (card_le_univ _)]
    linarith only [low,room]
  obtain ⟨w,ok⟩ := capped (⊥ : SimpleGraph (Fin t)) univ (selected X Y)ᶜ ban
    (v := 1) (by decide) cost (fun _ _ => by simp) pay (by simp)
  have allow (i : Fin t) := ok.allowed i (mem_univ i)
  refine ⟨w,?_,fun i => mem_compl.mp (allow i).1,fun i h => (allow i).2 (mem_union_left _ h),
    fun i h => (allow i).2 (mem_union_right _ h)⟩
  intro i j eq
  exact card_le_one.mp (ok.cap (w j)) i (mem_filter.mpr ⟨mem_univ _,eq⟩)
    j (mem_filter.mpr ⟨mem_univ _,rfl⟩)

end Greedy

omit [DecidableEq V] in
theorem palettes (w : Fin t → C) (few : 2*(selected X Y).card ≤ Fintype.card C+2)
    (room : (Fintype.card C:ℝ)/2 + 1 + t + 2*((d/6:ℕ):ℝ) ≤ Fintype.card C) :
    ∃ T U : Finset C, T.card = d/6 ∧ U.card = d/6 ∧ Disjoint T U ∧
      (∀ c ∈ T ∪ U, c ∉ selected X Y) ∧ ∀ i, w i ∉ T ∪ U := by
  let S := selected X Y ∪ univ.image w
  have used : S.card ≤ (selected X Y).card + t :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)
  have need : 2*(d/6) + S.card ≤ Fintype.card C := by
    have low : 2*((selected X Y).card:ℝ) ≤ Fintype.card C+2 := by exact_mod_cast few
    have high : (S.card:ℝ) ≤ (selected X Y).card + (t:ℝ) := by exact_mod_cast used
    exact_mod_cast (show 2*((d/6:ℕ):ℝ) + S.card ≤ Fintype.card C by
      linarith only [low,high,room])
  obtain ⟨T,st,ct⟩ := exists_subset_card_eq (s := Sᶜ) (n := d/6) (by rw [card_compl]; omega)
  obtain ⟨U,su,cu⟩ := exists_subset_card_eq (s := Sᶜ \ T) (n := d/6)
    (by rw [card_sdiff_of_subset st,card_compl]; omega)
  have good : T ∪ U ⊆ Sᶜ := union_subset st (su.trans sdiff_subset)
  exact ⟨T,U,ct,cu,disjoint_left.mpr (fun _ ht hu => (mem_sdiff.mp (su hu)).2 ht),
    fun _ hc h => mem_compl.mp (good hc) (mem_union_left _ h),
    fun i h => mem_compl.mp (good h) (mem_union_right _ (mem_image_of_mem w (mem_univ i)))⟩

end MultiTotal.Typed.Pair

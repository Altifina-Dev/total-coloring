import MultiTotal.Basic

/-! Section 4, Step 1. We remove an old color by covering tight vertices and
orienting the edges of its original class that touch a forbidden endpoint. -/

namespace MultiTotal.Graph

open Finset
open scoped Classical

variable {V E : Type} (G : Graph V E)

private theorem degree_of_palette {J : Finset E} {A : Finset ℕ} {c : E → ℕ}
    (hc : G.Proper J c) (hA : ∀ e ∈ J, c e ∈ A) (v : V) :
    (G.star J v).card ≤ A.card :=
  card_le_card_of_injOn c (fun e he => hA e ((G.mem_star).mp he).1) (hc v)

private theorem degree_split {J R : Finset E} (h : Disjoint J R) (v : V) :
    (G.star (J ∪ R) v).card = (G.star J v).card + (G.star R v).card := by
  unfold star
  rw [filter_union, card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]

private theorem class_matching {J K : Finset E} {c : E → ℕ} {i : ℕ}
    (hc : G.Proper J c) (hK : K ⊆ J) (hi : ∀ e ∈ K, c e = i) :
    G.Matching K := by
  intro v
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨heK, hev⟩ := (G.mem_star).mp he
  obtain ⟨hfK, hfv⟩ := (G.mem_star).mp hf
  exact hc v ((G.mem_star).mpr ⟨hK heK, hev⟩) ((G.mem_star).mpr ⟨hK hfK, hfv⟩)
    ((hi e heK).trans (hi f hfK).symm)

/-- Combine assignments on two pieces whose images are disjoint. -/
private theorem join_assignments {C : Type} {L R : Finset E} {f g h : E → C}
    (hf : Set.InjOn f ↑L) (hg : Set.InjOn g ↑R)
    (diff : ∀ e ∈ L, ∀ e' ∈ R, f e ≠ g e')
    (hl : ∀ e ∈ L, h e = f e) (hr : ∀ e ∈ R, h e = g e) :
    Set.InjOn h ↑(L ∪ R) := by
  intro e he e' he' eq
  rcases mem_union.mp he with he | he <;> rcases mem_union.mp he' with he' | he'
  · exact hf he he' ((hl _ he).symm.trans (eq.trans (hl _ he')))
  · exact (diff e he e' he' ((hl _ he).symm.trans (eq.trans (hr _ he')))).elim
  · exact (diff e' he' e he ((hl _ he').symm.trans (eq.symm.trans (hr _ he)))).elim
  · exact hg he he' ((hr _ he).symm.trans (eq.trans (hr _ he')))

/-- The new tails in W are distinct and were unavailable to the old orientation. -/
private theorem add_postponed {R F : Finset E} {T W U : Finset V}
    (hr : G.Oriented R T) (hf : G.Matching F)
    (hw : ∀ e ∈ F, ∃ v, G.Inc v e ∧ v ∈ W)
    (hRF : Disjoint R F) (hTW : Disjoint T W) (hu : T ∪ W ⊆ U) :
    G.Oriented (R ∪ F) U := by
  obtain ⟨f, hinj, htail⟩ := hr
  let g (e : E) := if G.a e ∈ W then G.a e else G.b e
  have hg (e : E) (he : e ∈ F) : G.Inc (g e) e ∧ g e ∈ W := by
    obtain ⟨v, hv, hvW⟩ := hw e he
    unfold g
    split
    · exact ⟨Or.inl rfl, by assumption⟩
    · rename_i h
      rcases hv with h' | h'
      · exact (h (h'.symm ▸ hvW)).elim
      · exact ⟨Or.inr rfl, h'.symm ▸ hvW⟩
  have g_inj : Set.InjOn g ↑F := by
    intro e he e' he' eq
    exact card_le_one_iff.mp (hf (g e)) ((G.mem_star).mpr ⟨he, (hg e he).1⟩)
      ((G.mem_star).mpr ⟨he', eq.symm ▸ (hg e' he').1⟩)
  let t (e : E) := if e ∈ R then f e else g e
  have tl (e : E) (he : e ∈ R) : t e = f e := ite_eq_left he
  have tr (e : E) (he : e ∈ F) : t e = g e := ite_eq_right (disjoint_left.mp hRF.symm he)
  refine ⟨t, join_assignments hinj g_inj ?_ tl tr, ?_⟩
  · intro e he e' he' eq
    exact disjoint_left.mp hTW (htail e he).2 (eq.symm ▸ (hg e' he').2)
  · intro e he
    rcases mem_union.mp he with he | he
    · rw [tl e he]
      exact ⟨(htail e he).1, hu (mem_union.mpr (Or.inl (htail e he).2))⟩
    · rw [tr e he]
      exact ⟨(hg e he).1, hu (mem_union.mpr (Or.inr (hg e he).2))⟩

private theorem color_matching {L M : Finset E} {P : Finset ℕ} {S : V → Finset ℕ}
    {i : ℕ} (hi : i ∉ P) (hML : Disjoint M L) (hm : G.Matching M)
    (ha : ∀ e ∈ M, ∀ v, G.Inc v e → i ∉ S v) (hp : G.Paint L P S) :
    G.Paint (M ∪ L) (insert i P) S := by
  obtain ⟨c, hc, hpal⟩ := hp
  let d (e : E) := if e ∈ M then i else c e
  have dm (e : E) (he : e ∈ M) : d e = i := ite_eq_left he
  have dl (e : E) (he : e ∈ L) : d e = c e := ite_eq_right (disjoint_left.mp hML.symm he)
  refine ⟨d, ?_, ?_⟩
  · intro v
    have hm' : Set.InjOn (fun _ : E => i) ↑(G.star M v) :=
      fun _ he _ he' _ => card_le_one_iff.mp (hm v) he he'
    rw [show G.star (M ∪ L) v = G.star M v ∪ G.star L v by unfold star; rw [filter_union]]
    refine join_assignments hm' (hc v) ?_
      (fun e he => dm e ((G.mem_star).mp he).1) (fun e he => dl e ((G.mem_star).mp he).1)
    intro _ _ e he eq
    exact hi (eq.symm ▸ (hpal e ((G.mem_star).mp he).1).1)
  · intro e he
    rcases mem_union.mp he with he | he
    · rw [dm e he]
      exact ⟨mem_insert_self _ _, ha e he⟩
    · rw [dl e he]
      exact ⟨mem_insert_of_mem (hpal e he).1, (hpal e he).2⟩

private theorem repartition {J R₀ K M₀ M R : Finset E}
    (h₁ : Disjoint J R₀) (h₂ : K ⊆ J) (h₃ : M₀ ⊆ K)
    (h₄ : Disjoint M R) (h₅ : M ∪ R = M₀ ∪ R₀) :
    Disjoint R (K \ M₀) ∧ Disjoint (J \ K) (R ∪ (K \ M₀)) ∧
    Disjoint M ((J \ K) ∪ (R ∪ (K \ M₀))) ∧
    J ∪ R₀ = M ∪ ((J \ K) ∪ (R ∪ (K \ M₀))) := by
  simp only [disjoint_left, Finset.subset_iff, Finset.ext_iff, mem_union, mem_sdiff] at *
  grind

/-- A vertex at equality must lose a forbidden color or an incident edge. -/
private theorem updated_degree {M L : Finset E} {t i : ℕ} {P Q : Finset ℕ}
    (hi : i ∉ P) (hML : Disjoint M L) (v : V)
    (hd : (G.star (M ∪ L) v).card + (insert i P ∩ Q).card ≤ t + 1 + 3)
    (hz : i ∉ Q → (G.star (M ∪ L) v).card + (insert i P ∩ Q).card = t + 1 + 3 →
      1 ≤ (G.star M v).card) :
    (G.star L v).card + (P ∩ Q).card ≤ t + 3 := by
  rw [G.degree_split hML] at hd hz
  by_cases hv : i ∈ Q
  · have hi' : i ∉ P ∩ Q := fun h => hi (mem_inter.mp h).1
    rw [insert_inter_of_mem hv, card_insert_of_notMem hi'] at hd
    omega
  · specialize hz hv
    rw [insert_inter_of_notMem hv] at hd hz
    omega

variable [Fintype V]

/-- At each step J carries the restriction of the original edge coloring.
R₀ consists of the postponed edges, with distinct tails at vertices that
forbid none of the colors left. -/
theorem extend_via
    (cover : ∀ {M₀ R₀ : Finset E} {T W Z : Finset V},
      Disjoint M₀ R₀ → Disjoint W (T ∪ Z) → G.Matching M₀ → G.Avoids M₀ W →
      G.Oriented R₀ T →
      (∀ v ∈ Z, 1 + 2 * (if v ∈ T then 1 else 0) ≤ (G.star R₀ v).card) →
      ∃ M R : Finset E, Disjoint M R ∧ M ∪ R = M₀ ∪ R₀ ∧ G.Matching M ∧
        G.Avoids M W ∧ G.Oriented R T ∧ ∀ v ∈ Z, 1 ≤ (G.star M v).card)
    (finish : ∀ {L : Finset E} {P : Finset ℕ} {S : V → Finset ℕ},
      P.card = 3 → G.Oriented L (univ.filter fun v => Disjoint P (S v)) →
      (∀ v, (G.star L v).card + (P ∩ S v).card ≤ 3) → G.Paint L P S)
    {L : Finset E} {A B : Finset ℕ} {S : V → Finset ℕ}
    (hAB : Disjoint A B) (hB : B.card = 3) (hs : ∀ v, (S v).card ≤ 1)
    (c : E → ℕ) (hc : G.Proper L c) (hA : ∀ e ∈ L, c e ∈ A) :
    G.Paint L (A ∪ B) S := by
  suffices paint : ∀ (D : Finset ℕ) (J R₀ : Finset E), Disjoint D B → Disjoint J R₀ →
      G.Proper J c → (∀ e ∈ J, c e ∈ D) →
      G.Oriented R₀ (univ.filter fun v => Disjoint (D ∪ B) (S v)) →
      (∀ v, (G.star (J ∪ R₀) v).card + ((D ∪ B) ∩ S v).card ≤ D.card + 3) →
      G.Paint (J ∪ R₀) (D ∪ B) S by
    have ho : G.Oriented ∅ (univ.filter fun v => Disjoint (A ∪ B) (S v)) :=
      ⟨G.a, by simp, by simp⟩
    have hd (v : V) :
        (G.star (L ∪ ∅) v).card + ((A ∪ B) ∩ S v).card ≤ A.card + 3 := by
      rw [union_empty]
      exact Nat.add_le_add (G.degree_of_palette hc hA v)
        ((card_le_card inter_subset_right).trans ((hs v).trans (by decide)))
    simpa only [union_empty] using paint A L ∅ hAB (by simp) hc hA ho hd
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro J R₀ _ _ _ hJ ho hd
    have h : J = ∅ := eq_empty_iff_forall_notMem.mpr fun e he => notMem_empty _ (hJ e he)
    subst J
    simp only [empty_union, card_empty, Nat.zero_add] at ho hd ⊢
    exact finish hB ho hd
  | @insert i D hi ih =>
    intro J R₀ hDB hJR hcJ hJ ho hd
    obtain ⟨hiB, hDB'⟩ := disjoint_insert_left.mp hDB
    rw [insert_union] at ho hd ⊢
    rw [card_insert_of_notMem hi] at hd
    let P := D ∪ B
    have hiP : i ∉ P := fun h => (mem_union.mp h).elim hi hiB
    let T := univ.filter fun v => Disjoint (insert i P) (S v)
    let W := univ.filter fun v => i ∈ S v
    let Z := univ.filter fun v => i ∉ S v ∧
      (G.star (J ∪ R₀) v).card + (insert i P ∩ S v).card = D.card + 1 + 3
    have hWT : Disjoint W T := by
      refine disjoint_left.mpr fun v hv ht => ?_
      exact disjoint_left.mp (mem_filter.mp ht).2 (mem_insert_self _ _) (mem_filter.mp hv).2
    have hWZ : Disjoint W Z :=
      disjoint_left.mpr fun _ hv hz => (mem_filter.mp hz).2.1 (mem_filter.mp hv).2
    -- The original class splits into the safe matching M₀ and edges touching W.
    let K := J.filter fun e => c e = i
    let M₀ := K.filter fun e => ∀ v, G.Inc v e → v ∉ W
    have hK : K ⊆ J := filter_subset _ _
    have hM₀ : M₀ ⊆ K := filter_subset _ _
    have hm₀ : G.Matching M₀ :=
      G.class_matching (i := i) hcJ (fun _ he => hK (hM₀ he))
        (fun _ he => (mem_filter.mp (hM₀ he)).2)
    have ha₀ : G.Avoids M₀ W := fun _ he => (mem_filter.mp he).2
    have hreq (v : V) (hv : v ∈ Z) :
        1 + 2 * (if v ∈ T then 1 else 0) ≤ (G.star R₀ v).card := by
      have heq := (mem_filter.mp hv).2.2
      rw [G.degree_split hJR] at heq
      have hj := G.degree_of_palette hcJ hJ v
      rw [card_insert_of_notMem hi] at hj
      split
      · rename_i ht
        rw [disjoint_iff_inter_eq_empty.mp (mem_filter.mp ht).2, card_empty] at heq
        omega
      · have hb : (insert i P ∩ S v).card ≤ 1 :=
          (card_le_card inter_subset_right).trans (hs v)
        omega
    obtain ⟨M, R, hMR, heq, hm, ha, hr, hz⟩ :=
      cover (hJR.mono_left (fun _ he => hK (hM₀ he)))
        (disjoint_union_right.mpr ⟨hWT, hWZ⟩) hm₀ ha₀ ho hreq
    obtain ⟨hRF, hjr, hml, hsplit⟩ := repartition hJR hK hM₀ hMR heq
    have hor : G.Oriented (R ∪ (K \ M₀)) (univ.filter fun v => Disjoint P (S v)) := by
      refine G.add_postponed hr ?_ ?_ hRF hWT.symm ?_
      · exact G.class_matching (i := i) hcJ (fun _ he => hK (mem_sdiff.mp he).1)
          (fun _ he => (mem_filter.mp (mem_sdiff.mp he).1).2)
      · intro e he
        by_contra! h
        exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1, h⟩)
      · intro v hv
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases mem_union.mp hv with ht | hw
        · exact (disjoint_insert_left.mp (mem_filter.mp ht).2).2
        · refine disjoint_left.mpr fun x hx hx' => ?_
          have hxi := card_le_one_iff.mp (hs v) hx' (mem_filter.mp hw).2
          exact hiP (hxi ▸ hx)
    have hnew (v : V) :
        (G.star ((J \ K) ∪ (R ∪ (K \ M₀))) v).card + (P ∩ S v).card ≤ D.card + 3 := by
      refine G.updated_degree hiP hml v (hsplit ▸ hd v) ?_
      intro hv ht
      exact hz v (mem_filter.mpr ⟨mem_univ _, hv, by rw [hsplit]; exact ht⟩)
    have hc' : G.Proper (J \ K) c := by
      intro v
      exact (hcJ v).mono (by
        intro e he
        obtain ⟨h, h'⟩ := (G.mem_star).mp he
        exact (G.mem_star).mpr ⟨(mem_sdiff.mp h).1, h'⟩)
    have hJ' (e : E) (he : e ∈ J \ K) : c e ∈ D := by
      obtain ⟨hej, hek⟩ := mem_sdiff.mp he
      exact (mem_insert.mp (hJ e hej)).resolve_left fun h => hek (mem_filter.mpr ⟨hej, h⟩)
    rw [hsplit]
    refine G.color_matching hiP hml hm ?_ (ih _ _ hDB' hjr hc' hJ' hor hnew)
    exact fun e he v hv hi' => ha e he v hv (mem_filter.mpr ⟨mem_univ _, hi'⟩)

end MultiTotal.Graph

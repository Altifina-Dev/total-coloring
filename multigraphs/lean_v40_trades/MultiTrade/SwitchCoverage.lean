import MultiTrade.SwitchPainting

/-! Exact changes in the two coverage counts. Parallel edges cause
no ambiguity because properness identifies the edge at the center
once its color has been specified. -/

namespace MultiTotal.Trade.Switch

open Finset
open scoped Classical
noncomputable section

variable {V E L I : Type} {G : Graph V E}

private theorem decrement (M N : G.Painting L) (S : Finset V) (x : V)
    (out : x ∉ S) (l : L)
    (used : ∃ y ∈ S, ∃ e, G.Inc x e ∧ G.Inc y e ∧ M.color e = l ∧ N.color e ≠ l)
    (source : ∀ v ∈ S, ∀ e, G.Inc v e → M.color e = l → N.color e ≠ M.color e → G.Inc x e)
    (kept : ∀ v ∈ S, ∀ e, G.Inc v e → N.color e = l → N.color e = M.color e) :
    N.coverage S l + 1 = M.coverage S l := by
  obtain ⟨y,hy,e,hx,he,col,ne⟩ := used
  have xy : x ≠ y := fun eq => out (eq.symm ▸ hy)
  have miss : y ∉ S.filter (N.hit l) := by
    intro hit
    obtain ⟨a,ha,eq⟩ := (mem_filter.mp hit).2
    have old := (kept y hy a ha eq).symm.trans eq
    obtain rfl := M.proper ha he (old.trans col.symm)
    exact ne eq
  have drop : S.filter (M.hit l) = insert y (S.filter (N.hit l)) := by
    ext v
    rw [mem_insert,mem_filter,mem_filter]
    constructor
    · rintro ⟨hv,a,ha,eq⟩
      by_cases same : N.color a = M.color a
      · exact Or.inr ⟨hv,a,ha,same.trans eq⟩
      · have xa := source v hv a ha eq same
        have xv : x ≠ v := fun eq => out (eq.symm ▸ hv)
        obtain rfl := M.proper xa hx (eq.trans col.symm)
        exact Or.inl (same_end xa ha he xv xy)
    · rintro (rfl | ⟨hv,a,ha,eq⟩)
      · exact ⟨hy,e,he,col⟩
      · exact ⟨hv,a,ha,(kept v hv a ha eq).symm.trans eq⟩
  rw [Graph.Painting.coverage,Graph.Painting.coverage,drop,card_insert_of_notMem miss]

variable {M : G.Painting L} {O : Finset V} {A B : I → Finset V}
    {x : I → V} {P Q : I → Finset L} {σ : I → L ≃ L}
    (h : Switch G M O A B x P Q σ)

theorem unchanged_left (i : I) {v : V} (hv : v ∈ A i) {l : L}
    (hp : l ∉ P i) (hq : l ∉ Q i) : h.painting.hit l v ↔ M.hit l v := by
  constructor
  · rintro ⟨e,he,rfl⟩
    by_cases ne : h.painting.color e = M.color e
    · exact ⟨e,he,ne.symm⟩
    · exact (hq (h.changed_left hv he ne).2.2.1).elim
  · rintro ⟨e,he,rfl⟩
    by_cases ne : h.painting.color e = M.color e
    · exact ⟨e,he,ne⟩
    · exact (hp (h.changed_left hv he ne).2.1).elim

theorem unchanged (i : I) {v : V} (hv : v ∈ A i ∪ B i) {l : L}
    (hp : l ∉ P i) (hq : l ∉ Q i) : h.painting.hit l v ↔ M.hit l v := by
  rcases mem_union.mp hv with ha | hb
  · exact h.unchanged_left i ha hp hq
  · exact h.reverse.unchanged_left i hb hq hp

theorem unchanged_color (i : I) {v : V} (hv : v ∈ A i ∪ B i) {e : E}
    (he : G.Inc v e) (hp : M.color e ∉ P i) (hq : M.color e ∉ Q i) :
    h.painting.color e = M.color e := by
  by_contra ne
  rcases mem_union.mp hv with ha | hb
  · exact hp (h.changed_left ha he ne).2.1
  · exact hq (h.reverse.changed_left hb he ne).2.1

theorem color_iff {e : E} {l : L}
    (safe : ∀ i, G.Inc (x i) e → l ∉ P i ∧ l ∉ Q i) :
    h.painting.color e = l ↔ M.color e = l := by
  by_cases center : ∃ i, G.Inc (x i) e
  · obtain ⟨i,hi⟩ := center
    have fixed := (h.swap i).fixed l (safe i hi).1 (safe i hi).2
    rw [h.at_center hi]
    exact ⟨fun eq => (σ i).injective (eq.trans fixed.symm),fun eq => (congrArg (σ i) eq).trans fixed⟩
  · change recolor G M x σ e = l ↔ _
    have no : ¬∃ i, G.Inc (x i) e ∧ σ i (M.color e) ≠ M.color e :=
      fun ⟨i,hi,_⟩ => center ⟨i,hi⟩
    simp [recolor,no]

theorem outside_coverage (S : Finset V) (hs : ∀ v ∈ S, ∀ i, v ∉ A i ∪ B i) (l : L) :
    h.painting.coverage S l = M.coverage S l := by
  unfold Graph.Painting.coverage
  rw [filter_congr (fun v hv => h.outside (hs v hv) l)]

theorem loss_left (i : I) {l : L} (hp : l ∈ P i) :
    h.painting.coverage (A i) l + 1 = M.coverage (A i) l := by
  have out : x i ∉ A i :=
    fun hv => disjoint_left.mp (h.exterior i) (h.center i) (mem_union_left _ hv)
  apply decrement M h.painting (A i) (x i) out l
  · obtain ⟨y,hy,e,hx,he,col,miss⟩ := (h.swap i).first l hp
    refine ⟨y,hy,e,hx,he,col,?_⟩
    rw [h.at_center hx,col]
    exact fun eq => miss ⟨e,he,col.trans eq.symm⟩
  · exact fun _ hv _ he _ ne => (h.changed_left hv he ne).1
  · intro v hv e he eq
    by_contra ne
    exact disjoint_left.mp (h.swap i).dis hp (eq ▸ (h.changed_left hv he ne).2.2.1)

theorem gain_left (i : I) {l : L} (hq : l ∈ Q i) :
    h.painting.coverage (A i) l = M.coverage (A i) l + 1 := by
  have out : x i ∉ A i :=
    fun hv => disjoint_left.mp (h.exterior i) (h.center i) (mem_union_left _ hv)
  symm
  apply decrement h.painting M (A i) (x i) out l
  · obtain ⟨y,hy,e,hx,he,col,miss⟩ := (h.swap i).first _ ((h.swap i).right l hq)
    rw [(h.swap i).inv l] at miss
    exact ⟨y,hy,e,hx,he,by rw [h.at_center hx,col,(h.swap i).inv l],
      fun eq => miss ⟨e,he,eq⟩⟩
  · exact fun _ hv _ he _ ne => (h.changed_left hv he ne.symm).1
  · intro v hv e he eq
    by_contra ne
    exact disjoint_left.mp (h.swap i).dis (eq ▸ (h.changed_left hv he (Ne.symm ne)).2.1) hq

variable [DecidableEq L]

theorem coverage_left (i : I) (l : L) :
    h.painting.coverage (A i) l + (if l ∈ P i then 1 else 0) =
      M.coverage (A i) l + (if l ∈ Q i then 1 else 0) := by
  by_cases hp : l ∈ P i
  · rw [ite_eq_left hp,ite_eq_right (disjoint_left.mp (h.swap i).dis hp),add_zero]
    exact h.loss_left i hp
  by_cases hq : l ∈ Q i
  · rw [ite_eq_right hp,ite_eq_left hq,add_zero]
    exact h.gain_left i hq
  rw [ite_eq_right hp,ite_eq_right hq,Graph.Painting.coverage,Graph.Painting.coverage]
  rw [filter_congr (fun _ hv => h.unchanged_left i hv hp hq)]

theorem coverage_right (i : I) (l : L) :
    h.painting.coverage (B i) l + (if l ∈ Q i then 1 else 0) =
      M.coverage (B i) l + (if l ∈ P i then 1 else 0) :=
  h.reverse.coverage_left i l

end
end MultiTotal.Trade.Switch

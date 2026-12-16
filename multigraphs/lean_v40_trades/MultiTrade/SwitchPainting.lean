import MultiTrade.Switch

/-! Each changed edge has a unique center. At its other endpoint the
incoming color was absent. The same color may be exchanged at several
centers because the parts on which they act are disjoint. -/

namespace MultiTotal.Trade.Switch

open Finset
open scoped Classical
noncomputable section

variable {V E L I : Type}

def recolor (G : Graph V E) (M : G.Painting L) (x : I → V) (σ : I → L ≃ L) (e : E) : L :=
  if h : ∃ i, G.Inc (x i) e ∧ σ i (M.color e) ≠ M.color e
  then σ h.choose (M.color e) else M.color e

variable {G : Graph V E} {M : G.Painting L} {O : Finset V} {A B : I → Finset V}
    {x : I → V} {P Q : I → Finset L} {σ : I → L ≃ L}
    {e f : E} {v : V} {i j : I}

private theorem moved (ne : recolor G M x σ e ≠ M.color e) :
    ∃ i, G.Inc (x i) e ∧ recolor G M x σ e = σ i (M.color e) := by
  unfold recolor at ne ⊢
  split
  · rename_i h
    exact ⟨h.choose,h.choose_spec.1,rfl⟩
  · rename_i h
    exact (ne (by simp [h])).elim

theorem same_end {a b c : V} (ha : G.Inc a e) (hb : G.Inc b e) (hc : G.Inc c e)
    (ab : a ≠ b) (ac : a ≠ c) : b = c := by
  grind [Graph.Inc]

variable (h : Switch G M O A B x P Q σ)
include h

private theorem target (hx : G.Inc (x i) e) (hv : G.Inc v e) (ne : x i ≠ v)
    (change : σ i (M.color e) ≠ M.color e) :
    ((v ∈ A i ∧ M.color e ∈ P i) ∨ (v ∈ B i ∧ M.color e ∈ Q i)) ∧
      ¬M.hit (σ i (M.color e)) v := by
  by_cases hp : M.color e ∈ P i
  · obtain ⟨y,hy,a,ha,hay,eq,miss⟩ := (h.swap i).first _ hp
    have same := M.proper ha hx eq
    subst a
    have diff : x i ≠ y := fun eq =>
      disjoint_left.mp (h.exterior i) (h.center i) (mem_union_left _ (eq.symm ▸ hy))
    obtain rfl := same_end hx hv hay ne diff
    exact ⟨.inl ⟨hy,hp⟩,miss⟩
  · have hq : M.color e ∈ Q i :=
      by_contra fun hn => change ((h.swap i).fixed _ hp hn)
    obtain ⟨y,hy,a,ha,hay,eq,miss⟩ := (h.swap i).second _ hq
    have same := M.proper ha hx eq
    subst a
    have diff : x i ≠ y := fun eq =>
      disjoint_left.mp (h.exterior i) (h.center i) (mem_union_right _ (eq.symm ▸ hy))
    obtain rfl := same_end hx hv hay ne diff
    exact ⟨.inr ⟨hy,hq⟩,miss⟩

private theorem unique_center (hi : G.Inc (x i) e) (hj : G.Inc (x j) e)
    (change : σ i (M.color e) ≠ M.color e) : i = j := by
  apply h.inj
  by_contra ne
  have side := (h.target hi hj ne change).1
  exact disjoint_left.mp (h.exterior i) (h.center j) (mem_union.mpr
    (side.imp And.left And.left))

theorem center_color (hi : G.Inc (x i) e) :
    recolor G M x σ e = σ i (M.color e) := by
  unfold recolor
  split
  · rename_i he
    rw [h.unique_center he.choose_spec.1 hi he.choose_spec.2]
  · rename_i he
    exact Eq.symm (by_contra fun ne => he ⟨i,hi,ne⟩)

private theorem side_move (hn : ∀ i, x i ≠ v) (hv : G.Inc v e)
    (ne : recolor G M x σ e ≠ M.color e) :
    ∃ i, v ∈ A i ∪ B i ∧ G.Inc (x i) e ∧ ¬M.hit (recolor G M x σ e) v := by
  obtain ⟨j,hj,eq⟩ := moved ne
  obtain ⟨side,miss⟩ := h.target hj hv (hn j) (eq ▸ ne)
  exact ⟨j,mem_union.mpr (side.imp And.left And.left),hj,eq.symm ▸ miss⟩

private theorem unique_part (hi : v ∈ A i ∪ B i) (hj : v ∈ A j ∪ B j) : i = j :=
  by_contra fun ne => disjoint_left.mp (h.sep ne) hi hj

private theorem safe (he : G.Inc v e) (hf : G.Inc v f)
    (eq : recolor G M x σ e = recolor G M x σ f) : e = f := by
  by_cases center : ∃ i, x i = v
  · obtain ⟨i,rfl⟩ := center
    rw [h.center_color he,h.center_color hf] at eq
    exact M.proper he hf ((σ i).injective eq)
  have hn : ∀ i, x i ≠ v := fun i same => center ⟨i,same⟩
  by_cases ce : recolor G M x σ e = M.color e
  · by_cases cf : recolor G M x σ f = M.color f
    · exact M.proper he hf (ce.symm.trans (eq.trans cf))
    · obtain ⟨i,_,_,no⟩ := h.side_move hn hf cf
      exact (no ⟨e,he,ce.symm.trans eq⟩).elim
  · obtain ⟨i,hi,ei,no⟩ := h.side_move hn he ce
    by_cases cf : recolor G M x σ f = M.color f
    · exact (no ⟨f,hf,(eq.trans cf).symm⟩).elim
    obtain ⟨j,hj,fj,_⟩ := h.side_move hn hf cf
    obtain rfl := h.unique_part hi hj
    rw [h.center_color ei,h.center_color fj] at eq
    exact M.proper he hf ((σ i).injective eq)

def painting (h : Switch G M O A B x P Q σ) : G.Painting L :=
  ⟨recolor G M x σ,fun he hf eq => h.safe he hf eq⟩

theorem at_center (hi : G.Inc (x i) e) :
    h.painting.color e = σ i (M.color e) := h.center_color hi

theorem changed_left (hv : v ∈ A i) (he : G.Inc v e)
    (ne : h.painting.color e ≠ M.color e) :
    G.Inc (x i) e ∧ M.color e ∈ P i ∧ h.painting.color e ∈ Q i ∧
      ¬M.hit (h.painting.color e) v := by
  have hi : v ∈ A i ∪ B i := mem_union_left _ hv
  have hn : ∀ j, x j ≠ v := fun j eq =>
    disjoint_left.mp (h.exterior i) (eq ▸ h.center j) hi
  obtain ⟨j,hj,xe,no⟩ := h.side_move hn he ne
  obtain rfl := h.unique_part hi hj
  have ch : σ i (M.color e) ≠ M.color e := by rwa [← h.at_center xe]
  have hp := ((h.target xe he (hn i) ch).1.resolve_right
    fun t => disjoint_left.mp (h.apart i) hv t.1).2
  exact ⟨xe,hp,by rw [h.at_center xe]; exact (h.swap i).left _ hp,no⟩

theorem outside {v : V} (hv : ∀ i, v ∉ A i ∪ B i) (l : L) :
    h.painting.hit l v ↔ M.hit l v := by
  by_cases center : ∃ i, x i = v
  · obtain ⟨i,rfl⟩ := center
    have give (a : L) (old : M.hit a (x i)) : M.hit (σ i a) (x i) := by
      by_cases hp : a ∈ P i
      · obtain ⟨_,_,e,he,_,eq,_⟩ := (h.swap i).second _ ((h.swap i).left _ hp)
        exact ⟨e,he,eq⟩
      by_cases hq : a ∈ Q i
      · obtain ⟨_,_,e,he,_,eq,_⟩ := (h.swap i).first _ ((h.swap i).right _ hq)
        exact ⟨e,he,eq⟩
      rwa [(h.swap i).fixed _ hp hq]
    constructor
    · rintro ⟨e,he,rfl⟩
      rw [h.at_center he]
      exact give _ ⟨e,he,rfl⟩
    · intro old
      obtain ⟨e,he,eq⟩ := give l old
      exact ⟨e,he,by rw [h.at_center he,eq,(h.swap i).inv l]⟩
  have same (a : E) (ha : G.Inc v a) : h.painting.color a = M.color a := by
    by_contra ch
    obtain ⟨i,hi,_⟩ := h.side_move (fun j eq => center ⟨j,eq⟩) ha ch
    exact hv i hi
  constructor
  · rintro ⟨e,he,eq⟩
    exact ⟨e,he,(same _ he).symm.trans eq⟩
  · rintro ⟨e,he,eq⟩
    exact ⟨e,he,(same _ he).trans eq⟩

theorem at_exterior {v : V} (hv : v ∈ O) (l : L) :
    h.painting.hit l v ↔ M.hit l v :=
  h.outside (fun i => disjoint_left.mp (h.exterior i) hv) l

end
end MultiTotal.Trade.Switch

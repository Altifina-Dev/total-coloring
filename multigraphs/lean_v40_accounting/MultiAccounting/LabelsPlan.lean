import MultiGrouped.Built

/-! Retain the selected high set and distinguish true core boundary
names from original names joining two exterior vertices. Index four
marks the boundary. The heavy shore tests start at index five. -/

namespace MultiTotal.Division.Sites

open Finset Distribution
open private MultiTotal.Division.pick_home from MultiFactors.Home
open scoped Classical

variable {V E J : Type} {p D μ : ℕ} (S : Sites V J) (G : Graph V E)

open private MultiTotal.Division.Sites.counted from MultiGrouped.Plan

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem exact_plan (lab : V → E → Fin p → Bool) (dp : 0 < D) (mp : 0 < μ) :
    ∃ P : Plan G J p, S.Planned G lab D μ P ∧
      P.W = high S.exterior (S.loads G) D μ := by
  let W := high S.exterior (S.loads G) D μ
  have sub : W ⊆ S.exterior := high_sub _ _ _ _
  choose home shore both lead using
    MultiTotal.Division.pick_home S.exterior (S.loads G) D μ dp mp
  obtain ⟨P, hw, reg, labels, real, cell, side, choice, bags⟩ :=
    S.reserve_plan G lab W sub home shore
  have outer : P.W ⊆ S.exterior := hw.symm ▸ sub
  have rep {y : V} {i : J} (hi : S.ix y = some i) :
      y ∉ P.X ∧ y ∉ P.W ∧ P.cell y = some i := by
    have away : y ∉ P.X ∪ P.W := by simp [reg, hi]
    obtain ⟨a,b⟩ := not_or.mp (mt mem_union.mpr away)
    exact ⟨a,b,(cell y b).trans hi⟩
  refine ⟨P, ⟨reg, outer, ?_, cell, side, labels, real, ?_, ?_, ?_, ?_⟩, hw⟩
  · intro i b
    ext x
    simp only [Frame.part, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨out, hi, hb⟩
      exact ⟨(cell x out).symm.trans hi, (side x out).symm.trans hb⟩
    · rintro ⟨hi, hb⟩
      obtain ⟨_,out,cc⟩ := rep hi
      exact ⟨out,cc,(side x out).trans hb⟩
  · intro I few x hx ext
    rw [S.links_groups]
    have low : x ∉ W := hw ▸ disjoint_left.mp P.sep hx
    exact (low_links _ _ D μ x ext low I few).le
  · intro x hx
    have hx' : x ∈ W := hw ▸ hx
    obtain ⟨_,I,_,many⟩ := mem_filter.mp hx'
    rw [← S.links_groups G, links_star] at many
    refine (le_div_iff₀ (by positivity)).mpr (many.trans (Nat.cast_le.mpr (card_le_card ?_)))
    intro e he
    simp only [mem_filter] at he
    obtain ⟨star, hit⟩ := he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hit
    obtain ⟨a,b,_⟩ := rep (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, MultiTotal.Division.Sites.counted G real (G.mem_star.mp star).2
      (.reps x) ⟨rfl, Or.inr hx, a, b⟩⟩
  · intro i x hx
    obtain ⟨wh, at_i⟩ := mem_filter.mp hx
    have mem : x ∈ W := hw ▸ wh
    have at_home : home ⟨x, mem⟩ = i := Option.some.inj ((choice ⟨x,mem⟩).symm.trans at_i)
    have main := both ⟨x, mem⟩
    rw [at_home, ← S.toward_card G] at main
    rw [mul_comm (16*(μ:ℝ)), ← div_le_iff₀ (by positivity)]
    refine main.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro e he
    obtain ⟨star, hi⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _, MultiTotal.Division.Sites.counted G real (G.mem_star.mp star).2
      (.group x i) ⟨rfl, Or.inr wh, rep hi⟩⟩
  · intro x hx
    have mem : x ∈ W := hw ▸ hx
    rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div]
    exact (lead ⟨x,mem⟩).trans (Nat.cast_le.mpr (bags ⟨x,mem⟩))

end MultiTotal.Division.Sites

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ τ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}

open private MultiTotal.Graph.allShores MultiTotal.Graph.allShores_count from MultiGrouped.Class

private def exactBit (virt port original boundary : Prop) (shore : ℕ → Prop) : ℕ → Bool
  | 0 => decide virt
  | 1 => decide port
  | 2 => decide original
  | 3 => false
  | 4 => decide boundary
  | n+5 => decide (shore n)

variable [Fintype V] [Fintype U] [Fintype J]

theorem exact_classes [Fintype I] (B : Packing C G μ d θ) (S : Support C G H A d)
    (W M : Finset F) (hp : 0 < τ) (hd : 0 < d) (reg : ∀ x, G.deg x = d) :
    ∃ K : Classes B S W M τ, ∀ x, ∃ i, ∀ e, K.lab x e i = true ↔
      ∃ q, S.name q = e ∧ (¬P.exterior (G.a q.val) ∨ ¬P.exterior (G.b q.val)) := by
  let D := MultiTotal.Graph.allShores G P
  have room (x : V) : (D.heavy τ d x).card ≤ ⌈400/τ⌉₊ := by
    refine (D.heavy_size hp hd (reg x).le).trans (Nat.cast_le (α := ℝ) |>.mp ?_)
    exact (Nat.floor_le (show 0 ≤ 200/τ by positivity)).trans
      ((div_le_div_of_nonneg_right (by norm_num) hp.le).trans (Nat.le_ceil _))
  let code (x : V) : ↥(D.heavy τ d x) ↪ Fin ⌈400/τ⌉₊ :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb
      (by rw [Fintype.card_coe]; exact room x))
  let toPart (x : V) (i : I) (e : ↥A) :=
    ∃ q, S.name q = e ∧ G.Inc x q.val ∧ G.other x q.val ∈ P.part i
  let shore (z : B.Point U) (e : ↥A) (n : ℕ) :=
    ∃ x : V, B.project (.inl x) = z ∧ ∃ i : D.heavy τ d x,
      (code x i).val = n ∧ toPart x i.val e
  let lab (z : B.Point U) (e : ↥A) (k : Fin (⌈400/τ⌉₊+8)) :=
    exactBit (e.val ∈ W) (e.val ∈ M) (∃ q, S.name q = e)
      (∃ q, S.name q = e ∧ (¬P.exterior (G.a q.val) ∨ ¬P.exterior (G.b q.val))) (shore z e) k.val
  have boundary (x : B.Point U) : ∃ i, ∀ e, lab x e i = true ↔
      ∃ q, S.name q = e ∧ (¬P.exterior (G.a q.val) ∨ ¬P.exterior (G.b q.val)) :=
    ⟨⟨4,by omega⟩,fun _ => by simp only [lab,exactBit,decide_eq_true_eq]⟩
  refine ⟨⟨lab,?_,?_,?_,?_,?_⟩,boundary⟩
  · intro z _
    exact ⟨⟨0,by omega⟩,fun e => by simp only [lab,exactBit,decide_eq_true_eq]⟩
  · exact fun _ => ⟨⟨3,by omega⟩,fun _ => rfl⟩
  · exact fun _ => ⟨⟨1,by omega⟩,fun _ => by simp only [lab,exactBit,decide_eq_true_eq]⟩
  · exact fun _ => ⟨⟨2,by omega⟩,fun _ => by simp only [lab,exactBit,decide_eq_true_eq]⟩
  intro x hx i hi
  have heavy : i ∈ D.heavy τ d x := by
    refine mem_filter.mpr ⟨mem_univ _,Or.inl trivial,?_⟩
    exact hi.trans_eq (MultiTotal.Graph.allShores_count G P x i).symm
  let key : D.heavy τ d x := ⟨i,heavy⟩
  have off : ¬ C.inside (Sum.inl x : V ⊕ U) := Packing.outer_off ⟨x,hx,rfl⟩
  refine ⟨⟨(code x key).val+5,by have := (code x key).isLt; omega⟩,?_⟩
  intro e
  simp only [lab,exactBit,decide_eq_true_eq]
  constructor
  · rintro ⟨y,eq,j,hj,h⟩
    have same : y = x := Sum.inl.inj (B.isolated off _ eq)
    subst y
    have hk : j = key := (code x).injective (Fin.ext hj)
    subst j
    exact h
  · exact fun h => ⟨x,rfl,key,rfl,h⟩

end
end MultiTotal.Graph

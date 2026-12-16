import MultiGrouped.Padding
import MultiTotalNext.PadLabels
import MultiTotalNext.FirstLinks

/-! Initial incidence classes in Proposition 14.3. We allocate a bit to
each shore of every heavy core. In particular this covers all small cores
with the specified total load, even if one shore receives no edge. -/

namespace MultiTotal.Graph

open Finset TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E I J U F : Type} {P : Parts I V} {G : Graph V E} [Fintype E]
    [DecidableEq V] {μ d : ℕ} {θ τ : ℝ} {C : Grouping P J}
    {H : Graph (V ⊕ U) F} {A : Finset F}

private def allShores (G : Graph V E) (P : Parts I V) : PadClasses G I where
  parts := P
  original _ := True
  exterior := P.exterior
  undersized _ := False
  small _ := True

private theorem allShores_count (G : Graph V E) (P : Parts I V) (x : V) (i : I) :
    (((allShores G P).core x i).card:ℝ) =
      G.edgeTo (P.part i ∪ P.part (P.opposite i)) x := by
  rw [G.edgeTo_star,Nat.cast_inj]
  apply congrArg Finset.card
  ext e
  simp only [PadClasses.core,PadClasses.shore,allShores,mem_union,mem_filter,true_and]
  tauto

private def classBit (virt port original : Prop) (shore : ℕ → Prop) : ℕ → Bool
  | 0 => decide virt
  | 1 => decide port
  | 2 => decide original
  | 3 => false
  | n+4 => decide (shore n)

variable [Fintype V] [Fintype U] [Fintype J]

structure Classes (B : Packing C G μ d θ) (S : Support C G H A d) (W M : Finset F) (τ : ℝ) where
  lab : B.Point U → ↥A → Fin (⌈400/τ⌉₊+8) → Bool
  virt : ∀ x ∈ B.pad U, ∃ i, ∀ e : ↥A, lab x e i = true ↔ e.val ∈ W
  art : ∀ x, ∃ i, ∀ e, lab x e i = false
  port : ∀ x, ∃ i, ∀ e : ↥A, lab x e i = true ↔ e.val ∈ M
  boundary : ∀ x, ∃ i, ∀ e : ↥A, lab x e i = true ↔ ∃ q, S.name q = e
  shore : ∀ x : V, P.exterior x → ∀ i, τ*d/100 ≤ G.edgeTo (P.part i ∪ P.part (P.opposite i)) x →
    ∃ j, ∀ e : ↥A, lab (B.project (.inl x)) e j = true ↔
      ∃ q, S.name q = e ∧ G.Inc x q.val ∧ G.other x q.val ∈ P.part i

theorem classes [Fintype I] (B : Packing C G μ d θ) (S : Support C G H A d)
    (W M : Finset F) (hp : 0 < τ) (hd : 0 < d) (reg : ∀ x, G.deg x = d) :
    Nonempty (Classes B S W M τ) := by
  let D := allShores G P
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
    classBit (e.val ∈ W) (e.val ∈ M) (∃ q, S.name q = e) (shore z e) k.val
  refine ⟨⟨lab,?_,?_,?_,?_,?_⟩⟩
  · intro z _
    exact ⟨⟨0,by omega⟩,fun e => by simp only [lab,classBit,decide_eq_true_eq]⟩
  · exact fun _ => ⟨⟨3,by omega⟩,fun _ => rfl⟩
  · exact fun _ => ⟨⟨1,by omega⟩,fun _ => by simp only [lab,classBit,decide_eq_true_eq]⟩
  · exact fun _ => ⟨⟨2,by omega⟩,fun _ => by simp only [lab,classBit,decide_eq_true_eq]⟩
  intro x hx i hi
  have heavy : i ∈ D.heavy τ d x := by
    refine mem_filter.mpr ⟨mem_univ _,Or.inl trivial,?_⟩
    exact hi.trans_eq (allShores_count G P x i).symm
  let key : D.heavy τ d x := ⟨i,heavy⟩
  have off : ¬ C.inside (Sum.inl x : V ⊕ U) := Packing.outer_off ⟨x,hx,rfl⟩
  refine ⟨⟨(code x key).val+4,by have := (code x key).isLt; omega⟩,?_⟩
  intro e
  simp only [lab,classBit,decide_eq_true_eq]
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

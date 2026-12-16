import MultiTotalNext.PadShore
import MultiTotalNext.PadLayers

/-!
The split uses one class per shore once the total at a core reaches
the threshold. For a paired core both shores qualify together. At a
fixed point the single shore contributes only once.
-/

namespace MultiTotal.Stage

open Finset Factor PadClasses TotalColoring.Reserve
open scoped Classical

variable {V E I : Type} [Fintype E] [Fintype I] [DecidableEq E] {G : Graph V E}
    {C : PadClasses G I} {d j : ℕ} {R : Finset E} {x : V} {i : I} {τ θ₁ γ : ℝ}

section Heavy

variable {lab : V → E → Label τ}
    (ref : C.Refines τ d lab)
    (cl : ∀ x q, |(classCount G lab R x q : ℝ) - share j * classCount G lab univ x q| ≤ 6)
    (hx : C.exterior x) (hi : i ∈ C.heavy τ d x)

include ref cl hx hi

theorem shore_split :
    |((R ∩ C.shore x i).card : ℝ) - share j * (C.shore x i).card| ≤ 6 := by
  rcases (C.shore x i).eq_empty_or_nonempty with h | ⟨e,he⟩
  · simp [h]
  · have c := cl x (lab x e)
    rwa [ref.count hx hi he R,ref.count hx hi he univ,univ_inter] at c

theorem core_split :
    |((R ∩ C.core x i).card : ℝ) - share j * (C.core x i).card| ≤ 12 := by
  have one := shore_split ref cl hx hi
  by_cases fixed : C.parts.opposite i = i
  · have same : C.core x i = C.shore x i := by
      ext e
      rw [C.mem_core,fixed,or_self]
    rw [same]
    exact one.trans (by norm_num)
  have two := shore_split ref cl hx ((C.heavy_opposite x i).mpr hi)
  have dis : Disjoint (C.shore x i) (C.shore x (C.parts.opposite i)) :=
    disjoint_left.mpr fun _ l r => fixed (C.shore_unique r l)
  have whole : (C.core x i).card =
      (C.shore x i).card + (C.shore x (C.parts.opposite i)).card := by
    have eq : C.core x i = C.shore x i ∪ C.shore x (C.parts.opposite i) := by
      ext e
      rw [C.mem_core,mem_union]
    rw [eq,card_union_of_disjoint dis]
  have sub : R ∩ C.core x i =
      (R ∩ C.shore x i) ∪ (R ∩ C.shore x (C.parts.opposite i)) := by
    ext e
    rw [mem_inter,C.mem_core,mem_union,mem_inter,mem_inter,and_or_left]
  rw [sub,card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right),
    whole,Nat.cast_add,Nat.cast_add]
  rw [abs_le] at one two ⊢
  constructor <;> linarith only [one.1,one.2,two.1,two.2]

end Heavy

section Small

variable {lab : V → E → Label (θ₁ * γ)}
    (ref : C.Refines (θ₁ * γ) d lab)
    (cl : ∀ x q, |(classCount G lab R x q : ℝ) - share j * classCount G lab univ x q| ≤ 6)
    (hx : C.exterior x) (hi : C.small i)

include ref cl hx hi

theorem shore_large (tp : 0 ≤ θ₁) (gs : γ ≤ 1) (many : θ₁*d/4 ≤ (C.shore x i).card) :
    |((R ∩ C.shore x i).card : ℝ) - share j * (C.shore x i).card| ≤ 6 := by
  have sub : C.shore x i ⊆ C.core x i := fun _ h => C.mem_core.mpr (.inl h)
  have below : θ₁ * γ * d / 100 ≤ ((C.shore x i).card : ℝ) := by
    have nn := Nat.cast_nonneg (α := ℝ) d
    linarith only [many,mul_nonneg tp nn,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gs tp) nn]
  exact shore_split ref cl hx (mem_filter.mpr
    ⟨mem_univ _,Or.inl hi,below.trans (Nat.cast_le.mpr (card_le_card sub))⟩)

theorem core_upper (eq : γ = 4*share j) (ts : θ₁ ≤ 1)
    (few : ((C.core x i).card : ℝ) ≤ (1-θ₁/2)*d) :
    ((R ∩ C.core x i).card : ℝ) ≤ share j * ((1-θ₁/2)*d) + 12 := by
  have nn : 0 ≤ share j := by unfold share; positivity
  by_cases heavy : θ₁ * γ * d / 100 ≤ ((C.core x i).card : ℝ)
  · have hit : i ∈ C.heavy (θ₁ * γ) d x :=
      mem_filter.mpr ⟨mem_univ _,Or.inl hi,heavy⟩
    linarith only [(abs_le.mp (core_split ref cl hx hit)).2,
      mul_le_mul_of_nonneg_left few nn]
  · have cheap : ((R ∩ C.core x i).card : ℝ) ≤ (C.core x i).card :=
      Nat.cast_le.mpr (card_le_card inter_subset_right)
    have pos := mul_nonneg nn (Nat.cast_nonneg (α := ℝ) d)
    rw [eq] at heavy
    linarith only [cheap,lt_of_not_ge heavy,pos,mul_le_mul_of_nonneg_right ts pos]

end Small

end MultiTotal.Stage

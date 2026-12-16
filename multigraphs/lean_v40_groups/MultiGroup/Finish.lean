import MultiGroup.Residual
import MultiTotalNext.PadUnion

/-!
Give each allowed pair a fixed number of parallel names before adding
the edges that realize the remaining demands. The two sets of names
are disjoint summands of the edge type.
-/

namespace MultiTotal.Group

open Finset Graph
open scoped Classical
noncomputable section

variable {V W E : Type}

private def parallel (H : Graph V E) (t : ℕ) : Graph V (E × Fin t) :=
  ⟨fun e => H.a e.1,fun e => H.b e.1,fun e => H.ne e.1⟩

private theorem parallel_degree [Fintype E] (H : Graph V E) (t : ℕ) (x : V) :
    (parallel H t).deg x = H.deg x * t := by
  have eq : (parallel H t).star univ x = (H.star univ x) ×ˢ univ := by
    ext e
    simp [Inc,parallel]
  rw [deg,eq,card_product,card_univ,Fintype.card_fin]
  rfl

private theorem parallel_bundle [Fintype E] (H : Graph V E) (t : ℕ) (x y : V) :
    ((parallel H t).bundle x y).card = (H.bundle x y).card * t := by
  have eq : (parallel H t).bundle x y = H.bundle x y ×ˢ univ := by
    ext e
    simp only [bundle,mem_product,mem_filter,mem_univ,true_and,and_true]
    rfl
  rw [eq,card_product,card_univ,Fintype.card_fin]

private def cross (V W : Type) : Graph (V ⊕ W) (V × W) :=
  ⟨fun e => .inl e.1,fun e => .inr e.2,fun _ => Sum.inl_ne_inr⟩

variable [Fintype V] [Fintype W]

private theorem cross_left (x : V) : (cross V W).deg (.inl x) = Fintype.card W := by
  have eq : (cross V W).star univ (.inl x) = ({x} : Finset V) ×ˢ univ := by
    ext e
    rw [mem_product]
    simp [Inc,cross]
  rw [deg,eq,card_product,card_singleton,card_univ,one_mul]

private theorem cross_right (y : W) : (cross V W).deg (.inr y) = Fintype.card V := by
  have eq : (cross V W).star univ (.inr y) = univ ×ˢ ({y} : Finset W) := by
    ext e
    rw [mem_product]
    simp [Inc,cross]
  rw [deg,eq,card_product,card_singleton,card_univ,mul_one]

private theorem cross_bundle (x : V) (y : W) :
    ((cross V W).bundle (.inl x) (.inr y)).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨(x,y),?_⟩
  ext e
  simp [bundle,Inc,cross,Prod.ext_iff]

private theorem complete_names (J : SimpleGraph V) (all : ∀ x y, J.Adj x y ↔ x ≠ y) :
    ∃ (E : Type) (_ : Fintype E) (L : Graph V E),
      (∀ x, L.deg x = Fintype.card V - 1) ∧ ∀ x y, x ≠ y → (L.bundle x y).card = 1 := by
  refine ⟨_,inferInstance,simpleNames J,?_,?_⟩
  · intro x
    have eq : J.neighborFinset x = univ.erase x := by
      ext y
      simp [all,ne_comm]
    rw [simpleNames_deg,← SimpleGraph.card_neighborFinset_eq_degree,
      eq,card_erase_of_mem (mem_univ _),card_univ]
  · intro x y ne
    rw [simpleNames_bundle,ite_eq_left ((all x y).mpr ne)]

theorem finish_ordinary {p : ℕ} (t : ℕ) (need rest : V → ℕ)
    (size : 4 ≤ Fintype.card V) (parity : Even (∑ x, rest x))
    (bounds : ∀ x, 7 * p ≤ 100 * rest x ∧ 100 * rest x ≤ 12 * p)
    (residual : ∀ x, (Fintype.card V - 1) * t + rest x = need x) :
    ∃ (E : Type) (_ : Fintype E) (H : Graph V E),
      (∀ x, H.deg x = need x) ∧ ∀ x y, x ≠ y → t ≤ (H.bundle x y).card := by
  obtain ⟨D,inst,R,degrees⟩ := realize_residual rest size parity bounds
  obtain ⟨F,inst',L,degL,one⟩ := complete_names (⊤ : SimpleGraph V) SimpleGraph.top_adj
  refine ⟨_,inferInstance,(parallel L t).overlay R,?_,?_⟩
  · intro x
    rw [overlay_deg,parallel_degree,degrees,degL,residual]
  · intro x y ne
    rw [overlay_bundle,parallel_bundle,one x y ne,one_mul]
    exact Nat.le_add_right _ _

theorem finish_pair (t : ℕ) (needA restA : V → ℕ) (needB restB : W → ℕ)
    (balance : ∑ x, restA x = ∑ y, restB y)
    (left : ∀ x, Fintype.card W * t + restA x = needA x)
    (right : ∀ y, Fintype.card V * t + restB y = needB y) :
    ∃ (E : Type) (_ : Fintype E) (H : Graph (V ⊕ W) E),
      (∀ e, (H.a e).isLeft ∧ (H.b e).isRight) ∧
      (∀ x, H.deg (.inl x) = needA x) ∧ (∀ y, H.deg (.inr y) = needB y) ∧
      ∀ x y, t ≤ (H.bundle (.inl x) (.inr y)).card := by
  obtain ⟨D,inst,R,pairs,degA,degB⟩ := realize_pair restA restB balance
  refine ⟨_,inferInstance,(parallel (cross V W) t).overlay R,?_,?_,?_,?_⟩
  · rintro (e | e)
    · exact ⟨rfl,rfl⟩
    · exact pairs e
  · intro x
    rw [overlay_deg,parallel_degree,cross_left,degA,left]
  · intro y
    rw [overlay_deg,parallel_degree,cross_right,degB,right]
  · intro x y
    rw [overlay_bundle,parallel_bundle,cross_bundle,one_mul]
    exact Nat.le_add_right _ _

end
end MultiTotal.Group

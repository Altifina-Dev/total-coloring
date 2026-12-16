import MultiShortcut.Data
import MultiTransfer.Direct

/-! Exceptional starts choose uniformly among eligible reserve
names. At most μ names are lost per occupied target, and at most
μ eligible names can end at the same vertex. -/

namespace MultiTotal.Shortcut.Data

open Finset Walk
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {R U : Finset E} {A B : I → Finset V} {S : Finset V}
    {d γ u L b ε : ℝ} {μ : ℕ} (h : Data G R A B S d γ u L μ)
    (occ : ∀ i, hits G U (A i ∪ B i) ≤ 2*b*d)
    (room : (μ:ℝ)*(2*b*d) ≤ ε*u/2)

include h occ room

theorem single_count (x : V) (i : I) (mass : ε < coreMass G R A B u x i) :
    ε*u/2 ≤ ((singleChoices G R ∅ U (A i ∪ B i) x).card:ℝ) := by
  let W := A i ∪ B i
  have occupied : ((W ∩ matched G U).card:ℝ) ≤ 2*b*d := by
    rw [card_matched]
    exact occ i
  have lost : (∑ y ∈ W ∩ matched G U, actual G R u x y)*u ≤ ε*u/2 := by
    rw [sum_mul]
    refine le_trans ?_ room
    calc
      _ ≤ ∑ _y ∈ W ∩ matched G U, (μ:ℝ) :=
        sum_le_sum fun y _ => (le_div_iff₀ h.up).mp (actual_cap_of G R h.up.le h.mult x y)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left occupied (Nat.cast_nonneg _)
  have count : coreMass G R A B u x i * u =
      (∑ y ∈ W ∩ matched G U, actual G R u x y)*u +
        ((singleChoices G R ∅ U W x).card:ℝ) := by
    rw [coreMass,← sum_inter_add_sum_sdiff W (matched G U) (actual G R u x),
      add_mul,actual_to G R u (W \ matched G U) x,div_mul_cancel₀ _ h.up.ne',
      singleChoices,sdiff_empty]
    rfl
  change ε*u/2 ≤ ((singleChoices G R ∅ U W x).card:ℝ)
  linarith only [mul_lt_mul_of_pos_right mass h.up,count,lost]

variable [Fintype I] (ep : 0 < ε)
include ep

theorem single_control (x : V) (i : I) (hi : assign S (coreMass G R A B u) ε x = some i) :
    let f := singleProb G R ∅ U (A i ∪ B i) x
    (∑ e, f e) = 1 ∧ (∀ e, 0 ≤ f e ∧ f e ≤ 2/(ε*u)) ∧
      ∀ y, (∑ e, if singleEnd G x e = y then f e else 0) ≤ (μ:ℝ)*(2/(ε*u)) := by
  let T := singleChoices G R ∅ U (A i ∪ B i) x
  have count : ε*u/2 ≤ (T.card:ℝ) := h.single_count occ room x i (assigned hi).2
  have pos := mul_pos ep h.up
  have tp : 0 < (T.card:ℝ) := (half_pos pos).trans_le count
  have cap : 1/(T.card:ℝ) ≤ 2/(ε*u) := by
    rw [div_le_div_iff₀ tp pos]
    linarith only [count]
  refine ⟨?_,?_,?_⟩
  · change (∑ e, if e ∈ T then 1/(T.card:ℝ) else 0) = 1
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
      ← mul_div_assoc,mul_one,div_self tp.ne']
  · intro e
    unfold singleProb
    split
    · exact ⟨by positivity,cap⟩
    exact ⟨le_rfl,(by positivity : 0 ≤ 1/(T.card:ℝ)).trans cap⟩
  · intro y
    let J := (univ.filter fun e => singleEnd G x e = y).filter fun e => e ∈ T
    have sub : J ⊆ R ∩ G.bundle x y := by
      intro e he
      obtain ⟨hy,hit⟩ := mem_filter.mp he
      refine mem_inter.mpr ⟨(mem_singleChoices.mp hit).1,?_⟩
      rw [← (mem_filter.mp hy).2]
      exact single_bundle hit
    have few : (J.card:ℝ) ≤ μ := Nat.cast_le.mpr ((card_le_card sub).trans (h.mult x y))
    change (∑ e, if singleEnd G x e = y then
      (if e ∈ T then 1/(T.card:ℝ) else 0) else 0) ≤ _
    rw [← sum_filter,← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul few cap (by positivity) (Nat.cast_nonneg _)

theorem single_cap (x : V) (i : I) (hi : assign S (coreMass G R A B u) ε x = some i) (e : E) :
    0 ≤ singleProb G R ∅ U (A i ∪ B i) x e ∧ singleProb G R ∅ U (A i ∪ B i) x e ≤ 2/(ε*u) :=
  (h.single_control occ room ep x i hi).2.1 e

theorem single_law :
    SingleLaw G R ∅ U A B (assign S (coreMass G R A B u) ε) (ε/(μ:ℝ)) u := by
  have mp : 0 < (μ:ℝ) := Nat.cast_pos.mpr h.mp
  have one : 1 ≤ (μ:ℝ) := Nat.one_le_cast.mpr h.mp
  have up := h.up
  intro x i hi
  obtain ⟨total,name,terminal⟩ := h.single_control occ room ep x i hi
  refine ⟨total,fun e => ⟨(name e).1,(name e).2.trans ?_⟩,fun y => (terminal y).trans ?_⟩
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right (div_le_self ep.le one) up.le)
  · rw [← mul_div_assoc,div_mul_eq_mul_div ε (μ:ℝ),div_div_eq_mul_div,mul_comm (μ:ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) mp.le)
      (mul_pos ep up).le

end
end MultiTotal.Shortcut.Data

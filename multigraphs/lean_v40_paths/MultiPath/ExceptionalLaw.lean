import MultiPath.Exceptional

/-! The uniform distribution on the available names. At a fixed terminal
there can be two eligible parallel names, each receiving the same mass. -/

namespace MultiTotal.Walk

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

def singleProb (G : Graph V E) (R F U : Finset E) (W : Finset V) (x : V) (e : E) : ℝ :=
  if e ∈ singleChoices G R F U W x then 1 / ((singleChoices G R F U W x).card : ℝ) else 0

variable {G : Graph V E} {R F U : Finset E} {W : Finset V} {x : V} {e : E}

theorem singleProb_pos :
    0 < singleProb G R F U W x e ↔ e ∈ singleChoices G R F U W x := by
  by_cases he : e ∈ singleChoices G R F U W x
  · have pos := card_pos.mpr (show (singleChoices G R F U W x).Nonempty from ⟨e, he⟩)
    rw [singleProb, ite_eq_left he]
    exact ⟨fun _ => he, fun _ => by positivity⟩
  · simp [singleProb, he]

variable [Fintype E] {D : V → ℝ} {A B : I → Finset V} {S : Finset V}
    {d N γ η u t l ε f : ℝ} {i : I} (p : ReserveData G R D A B S d N γ η u t l)

include p

theorem ReserveData.single_law (o : Occupied G U (A i) (B i) η d)
    (fee : ∀ x, ((G.star F x).card : ℝ) ≤ f) (room : 12 * η * d + f ≤ ε * u / 2)
    (x : V) (mass : ε < coreMass G R A B u x i) (ep : 0 < ε) :
    (∑ e, singleProb G R F U (A i ∪ B i) x e) = 1 ∧
    (∀ e, 0 ≤ singleProb G R F U (A i ∪ B i) x e ∧
      singleProb G R F U (A i ∪ B i) x e ≤ 2 / (ε * u)) ∧
    ∀ y, (∑ e, if singleEnd G x e = y then singleProb G R F U (A i ∪ B i) x e else 0) ≤
      4 / (ε * u) := by
  let L := singleChoices G R F U (A i ∪ B i) x
  have count : ε * u / 2 ≤ (L.card : ℝ) := p.single_count o fee room x mass
  have positive := mul_pos ep p.scale.up
  have lp : 0 < (L.card : ℝ) := (half_pos positive).trans_le count
  have cap : 1 / (L.card : ℝ) ≤ 2 / (ε * u) := by
    rw [div_le_div_iff₀ lp positive]
    linarith only [count]
  refine ⟨?_, ?_, ?_⟩
  · change (∑ e, if e ∈ L then 1 / (L.card : ℝ) else 0) = 1
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      ← mul_div_assoc, mul_one, div_self lp.ne']
  · intro e
    unfold singleProb
    split
    · exact ⟨by positivity, cap⟩
    · exact ⟨le_rfl, (by positivity : 0 ≤ 1 / (L.card : ℝ)).trans cap⟩
  · intro y
    let H := (univ.filter fun e => singleEnd G x e = y).filter fun e => e ∈ L
    have sub : H ⊆ R ∩ G.bundle x y := by
      intro e he
      obtain ⟨hy, h⟩ := mem_filter.mp he
      refine mem_inter.mpr ⟨(mem_singleChoices.mp h).1, ?_⟩
      rw [← (mem_filter.mp hy).2]
      exact single_bundle h
    have few : (H.card : ℝ) ≤ 2 := by exact_mod_cast (card_le_card sub).trans (p.mult x y)
    change (∑ e, if singleEnd G x e = y then
      (if e ∈ L then 1 / (L.card : ℝ) else 0) else 0) ≤ _
    rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul]
    refine (mul_le_mul few cap (by positivity) (by norm_num)).trans_eq ?_
    rw [← mul_div_assoc]
    norm_num

end
end MultiTotal.Walk

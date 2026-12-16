import MultiPath.Support
import MultiStep.Exceptional

/-!
## Single-edge transfers at exceptional starts

Only reserve names to free vertices of the assigned core are eligible.
We subtract protected names at the starting vertex after removing the
occupied targets. Parallel edges count separately in both operations.
-/

namespace MultiTotal.Walk

open Finset
open scoped Classical
noncomputable section

variable {V E I : Type} [DecidableEq V]

def singleEnd (G : Graph V E) (x : V) (e : E) : V :=
  if G.a e = x then G.b e else G.a e

variable [Fintype V] [DecidableEq E]

def singleChoices (G : Graph V E) (R F U : Finset E) (W : Finset V) (x : V) : Finset E :=
  ((G.star R x).filter fun e => singleEnd G x e ∈ W \ matched G U) \ F

variable {G : Graph V E} {R F U : Finset E} {W : Finset V} {x y : V} {e : E}

theorem mem_singleChoices :
    e ∈ singleChoices G R F U W x ↔ e ∈ R ∧ e ∉ F ∧ G.Inc x e ∧
      singleEnd G x e ∈ W ∧ ¬(G.star U (singleEnd G x e)).Nonempty := by
  simp only [singleChoices, mem_sdiff, mem_filter, Graph.mem_star, mem_matched]
  tauto

theorem single_inc (h : e ∈ singleChoices G R F U W x) (y : V) :
    G.Inc y e ↔ y = x ∨ y = singleEnd G x e := by
  have hx := (mem_singleChoices.mp h).2.2.1
  unfold singleEnd
  split <;> grind [Graph.Inc]

variable [Fintype E]

theorem single_bundle (h : e ∈ singleChoices G R F U W x) :
    e ∈ G.bundle x (singleEnd G x e) := by
  have hx := (mem_singleChoices.mp h).2.2.1
  have ne := G.ne e
  simp only [Graph.bundle, mem_filter, mem_univ, true_and]
  refine ⟨?_, hx, (single_inc h _).mpr (.inr rfl)⟩
  unfold singleEnd
  split <;> grind [Graph.Inc]

theorem single_charge (h : e ∈ singleChoices G R F U W x) {a b : V} (hab : e ∈ G.bundle a b) :
    (x = a ∧ singleEnd G x e = b) ∨ (x = b ∧ singleEnd G x e = a) := by
  simp only [Graph.bundle, mem_filter, mem_univ, true_and] at hab
  obtain ⟨ne, ha, hb⟩ := hab
  rw [single_inc h a] at ha
  rw [single_inc h b] at hb
  grind

namespace ReserveData

variable {D : V → ℝ} {A B : I → Finset V} {S : Finset V}
    {d N γ η u t l ε f : ℝ} {i : I} (p : ReserveData G R D A B S d N γ η u t l)

include p

theorem single_count (o : Occupied G U (A i) (B i) η d)
    (fee : ∀ x, ((G.star F x).card : ℝ) ≤ f) (room : 12 * η * d + f ≤ ε * u / 2)
    (x : V) (mass : ε < coreMass G R A B u x i) :
    ε * u / 2 ≤ ((singleChoices G R F U (A i ∪ B i) x).card : ℝ) := by
  let W := A i ∪ B i
  let L := (G.star R x).filter fun e => singleEnd G x e ∈ W \ matched G U
  have occ : ((W ∩ matched G U).card : ℝ) ≤ 6 * η * d := by
    rw [union_inter_distrib_right,
      card_union_of_disjoint ((p.zones.ab i).mono inter_subset_left inter_subset_left),
      Nat.cast_add, card_matched, card_matched]
    linarith only [o.left, o.right]
  have lost : (∑ y ∈ W ∩ matched G U, actual G R u x y) * u ≤ 12 * η * d := by
    rw [sum_mul]
    calc
      _ ≤ ∑ _y ∈ W ∩ matched G U, (2 : ℝ) := by
        refine sum_le_sum fun y _ => (le_div_iff₀ p.scale.up).mp ?_
        simpa only [Nat.cast_ofNat] using actual_cap_of G R p.scale.up.le p.mult x y
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        linarith only [occ]
  have count : coreMass G R A B u x i * u =
      (∑ y ∈ W ∩ matched G U, actual G R u x y) * u + L.card := by
    rw [coreMass, ← sum_inter_add_sum_sdiff W (matched G U) (actual G R u x),
      add_mul, actual_to G R u (W \ matched G U) x, div_mul_cancel₀ _ p.scale.up.ne']
    rfl
  have sub : L ⊆ singleChoices G R F U W x ∪ G.star F x := by
    intro e he
    by_cases h : e ∈ F
    · exact mem_union_right _ (G.mem_star.mpr ⟨h, (G.mem_star.mp (mem_filter.mp he).1).2⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨he, h⟩)
  have cut : (L.card : ℝ) ≤ ((singleChoices G R F U W x).card : ℝ) + (G.star F x).card := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  change ε * u / 2 ≤ ((singleChoices G R F U W x).card : ℝ)
  linarith only [mul_lt_mul_of_pos_right mass p.scale.up, count, lost, cut, fee x, room]

end ReserveData
end
end MultiTotal.Walk

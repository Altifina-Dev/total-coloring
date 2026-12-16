import MultiSlot.Setting
import MultiSlot.Realize
import MultiSlot.PairedGeometry

/-! Choose the ordinary vertex colors among those that survive the
exclusions. The parity bound holds for every placement of the slots. -/

namespace MultiTotal.Graph.Extraction

open Finset Selection Owners Slots Stage TotalColoring.Host
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} [DecidableRel G.underlying.Adj]
    {D n N J p r : ℕ} {α q : ℕ → ℝ} {β γ z a ν : ℝ} (X : G.Extraction D n N J α z a β γ)
    (c : Cutoffs N n)

local notation "T" => X.later.tests c
local notation "Z" => X.later.absorb (T)
local notation "P" => X.later.hostParts (T) X.bound X.positive X.first
local notation "η" => 3*Selection.rate N n
local notation "C" => Fin r ⊕ Fin p

variable {A : (G.spanning (G.keptEdges (X.later.hostParts (X.later.tests c)
    X.bound X.positive X.first))).Painting (Fin r ⊕ Fin p)}
    {f : ↥((X.later.absorb (X.later.tests c)).exterior G D) → Fin r ⊕ Fin p}

variable (concl : X.Conclusions c (weightThreshold z)) (reg : ∀ x, G.deg x = D)
    (sc : Slots.Scale D p a z c.lam c.ρ ν c.θ (3*Selection.rate N n))
    (late : X.LateColors c p r ν q A f)

include concl reg sc in
theorem target_room (i : ↥X.A ⊕ X.later.idx) (ht : X.targetPart c i) : ((P).part i).card ≤ 2*(D+2) := by
  have high := (X.slot_size c concl reg sc i ht).2
  exact_mod_cast (show (((P).part i).card:ℝ) ≤ 2*((D:ℝ)+2) by
    linarith only [high,Nat.cast_nonneg (α := ℝ) D])

include concl reg sc late

set_option maxHeartbeats 2800000 in
theorem ordinary_plan (pal : r+p = D+2) (i : ↥X.A ⊕ X.later.idx) (ht : X.targetPart c i)
    (fixed : (P).opposite i = i) :
    ∃ row : Row G.underlying ((P).part i) (X.excludeSlots c A f i) D charge,
      ∀ v, row.assigned v →
        (∀ x ∈ (P).part i, ∀ y ∈ (P).part i, G.underlying.Adj x y → v x ≠ v y) ∧
        (∀ l, (((P).part i).filter fun x => v x = l).card ≤ 2) ∧
        (Ordinary.columns ((P).part i).card (fun l => A.coverage ((P).part i) l +
          (((P).part i).filter fun x => v x = l).card)).card ≤ ((P).part i).card := by
  let S := (P).part i
  let F := X.excludeSlots c A f i
  let H := Ordinary.columns S.card (A.coverage S)
  have size : Fintype.card (C) = D+2 := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,pal]
  obtain ⟨cap,high⟩ := late.ordinary i fixed ht
  have le : (F.card:ℝ) ≤ 200*(η)*D := X.excluded_size c concl reg sc i
  have sub : (univ \ F).card = D+2-F.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,size]
  have budget : min S.card (D+2) ≤ (univ \ F).card ∧ H.card ≤ 2*(H \ F).card := by
    by_cases non : F.Nonempty
    · obtain ⟨sm,vis⟩ := X.excluded_visible c i non
      have low : 400*(η)*D ≤ (H.card:ℝ) :=
        (sc.wide (by unfold Selection.rate; positivity)).trans (high sm vis)
      have lost : 2*F.card ≤ H.card := by
        exact_mod_cast (show 2*(F.card:ℝ) ≤ (H.card:ℝ) by linarith only [low,le])
      have fits : S.card + F.card ≤ D := by
        have order : (S.card:ℝ) ≤ (1-c.ρ/2)*D := X.small_upper c concl i sm
        exact_mod_cast (show (S.card:ℝ) + F.card ≤ D by
          linarith only [order,le,mul_le_mul_of_nonneg_right sc.space (Nat.cast_nonneg (α := ℝ) D)])
      have rest := le_card_sdiff F H
      omega
    · have eq := not_nonempty_iff_eq_empty.mp non
      rw [eq,sdiff_empty,sdiff_empty,card_univ,size]
      exact ⟨min_le_right _ _,by omega⟩
  have degree (x) : G.underlying.degree x ≤ D := (G.degree_underlying_le x).trans_eq (reg x)
  obtain ⟨plan⟩ := Ordinary.plan G.underlying S H F size degree (X.target_room c concl reg sc i ht)
    budget.1 budget.2 cap
  exact ordinary_row G.underlying charge_large (A.coverage S) plan

end
end MultiTotal.Graph.Extraction

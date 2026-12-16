import MultiExpand.Mask
import MultiExpand.Shores
import MultiGroupBalance.Theorem

/-! The exact boundary count uses only original names. For an upper
bound at an ordinary part, enlarge the part to the full long side and
include the port matching. The total estimate still uses the original
part and the original names. -/

namespace MultiTotal.Physical

open Finset Graph GroupBalance Expand
open scoped Classical
noncomputable section

variable {V E W F Z : Type} [DecidableEq W] {H : Graph W F} {r : ℕ}

def PartCount (f : V → W) (K : Finset F) (j : ↥K ↪ E)
    (Y : H.Painting (Fin r)) (P : PairedParts W) (sides : Finset (Finset W))
    (d : ℕ) (γ : ℝ) (A : Finset V) (R : Finset E) (kind : Shortcut.PartType) (β : ℝ) : Prop :=
  ∃ (B : Finset W) (T : Finset F),
    (∀ x, x ∈ A ↔ f x ∈ B) ∧ T ⊆ K ∧ (∀ e : ↥K, j e ∈ R ↔ e.val ∈ T) ∧
    (kind.ungrouped →
      |(∑ c, (GroupBalance.count Y B T c : ℝ)) - (r:ℝ)*β*d| ≤ (2300+8200/γ)*d) ∧
    match kind with
    | .grouped t => B.card ≤ t
    | .ordinary => ∃ C ∈ sides, ∃ U V, B ⊆ U ∧ T ⊆ V ∧ Across H U C V ∧ Disjoint U C ∧
        (∀ e ∈ V, ∀ x ∈ C, ¬H.Inc x e) ∧ (U.card:ℝ) ≤ C.card + β*d + 2
    | .paired => B ∈ P.parts ∧ (∑ c, (Y.coverage B c:ℝ)) ≤ β*(d:ℝ)^2

namespace PartCount

variable [Fintype W] [Fintype Z] [DecidableEq E] {G : Graph V E} {D : Graph W Z}
    {f : V → W} {K : Finset F} {j : ↥K ↪ E} {Y B' : H.Painting (Fin r)}
    {P : PairedParts W} {sides : Finset (Finset W)} {U : Finset W}
    {weight : W → W → ℝ} {d : ℕ} {γ η b β : ℝ}
    {A : Finset V} {R : Finset E} {kind : Shortcut.PartType}
    (p : PartCount f K j Y P sides d γ A R kind β)
    (h : Names G H f K j) (good : GroupBalance.Balanced D U sides Y P weight d γ η b B')

include p h good

theorem each [Fintype F]
    (large : 3*10^8*(d:ℝ)^((1:ℝ)/3) ≤ (d:ℝ)^((7:ℝ)/8)) (c : Fin r) :
    Shortcut.boundaryHits G R (classes K j B' c) A ≤
      kind.cap (Fintype.card (Fin r)) d β + (d:ℝ)^((7:ℝ)/8) := by
  obtain ⟨B,T,eq,sub,mapped,_,info⟩ := p
  rw [h.mask B' A B eq T sub R mapped, Fintype.card_fin]
  cases kind with
  | grouped t =>
    have size : B.card ≤ t := info
    exact (Nat.cast_le.mpr ((good.size B T c).trans size)).trans
      (le_add_of_nonneg_right (by positivity))
  | ordinary =>
    obtain ⟨C,mem,X,Z,bx,tz,across,dis,off,offset⟩ := info
    refine le_trans (Nat.cast_le.mpr ?_) ((good.padding X C mem Z across dis off β offset c).trans
      (add_le_add le_rfl large))
    unfold GroupBalance.count
    refine (sum_le_sum_of_subset_of_nonneg bx (fun _ _ _ => Nat.zero_le _)).trans ?_
    exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ (filter_subset_filter _ tz))
  | paired =>
    obtain ⟨mem,load⟩ := info
    exact ((Nat.cast_le.mpr (count_le B' B T c)).trans (good.boundary B mem β load c)).trans
      (le_add_of_nonneg_right (by positivity))

theorem all (ungrouped : kind.ungrouped) :
    |(∑ c, Shortcut.boundaryHits G R (classes K j B' c) A) -
      Fintype.card (Fin r) * β*d| ≤ (2300+8200/γ)*d := by
  obtain ⟨B,T,eq,sub,mapped,total,_⟩ := p
  simp_rw [h.mask B' A B eq T sub R mapped]
  rw [Fintype.card_fin, ← Nat.cast_sum, good.totals, Nat.cast_sum]
  exact total ungrouped

end PartCount
end
end MultiTotal.Physical

import MultiReserve.Common

/-! Pointwise comparison for the active host. All names at a live
vertex are retained by induction. At a paired vertex the full active
degree counts the original boundary names, and the split test applies
directly to the final reserve. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk TotalColoring.Reserve
open scoped Classical
noncomputable section

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {d N r j k : ℕ} {Q : G.PadGraphs P N d}
    {γ η t ε θ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}
    {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    (c : Common G P Q A B S R R' F θ η γ t ε j k r)

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)

include c

theorem Common.live_degree (x : ↥(X)) (hx : x ∈ S) :
    ((H₀).star univ x).card = (H).deg x.val := by
  have full : narrow (H) (X) univ = univ := by ext; simp
  have live : x.val ∈ Stage.live G P N d := c.setting.live_eq ▸ mem_map.mpr ⟨x, hx, rfl⟩
  rw [← full, live_card G P Q univ x live]
  rfl

theorem Common.paired_degree (x : ↥(X)) (hx : x ∉ S) :
    (((H₀).star univ x).card : ℝ) = originalDegree G P N d x := by
  obtain ⟨z, hz⟩ := c.setting.zones.cover x hx
  obtain ⟨i, hi, ha, hb⟩ := c.setting.sides z
  have old : ∃ a, P.opposite a ≠ a ∧ x.val ∈ (P.part a).map Function.Embedding.inl := by
    rcases mem_union.mp hz with left | right
    · exact ⟨i, hi, ha ▸ mem_map.mpr ⟨x, left, rfl⟩⟩
    · exact ⟨P.opposite i, by rw [P.inv]; exact Ne.symm hi,
        hb ▸ mem_map.mpr ⟨x, right, rfl⟩⟩
  obtain ⟨a, pair, hit⟩ := old
  obtain ⟨v, hv, eq⟩ := mem_map.mp hit
  have same : x.val = .inl v := eq.symm
  have full : narrow (H) (X) univ = univ := by ext; simp
  rw [← full, paired_narrow_card G P Q c.setting.pads univ pair hv same,
    G.hostReal_card P Q v, originalDegree, same]
  rfl

theorem Common.point (host : ∀ x, (H).deg x = d) (eq : γ = 4 * share j) (x : ↥(X)) :
    share j * ((H₀).star univ x).card ≤ ((H₀).star (narrow (H) (X) R') x).card +
      (6 + 64 * ((Real.log d)^2 / (t * γ))) := by
  by_cases hx : x ∈ S
  · rw [c.live_degree x hx, host]
    have low := (c.final.live x hx).1
    rw [mul_div_assoc] at low
    linarith only [c.first.low, low]
  obtain ⟨z, hz⟩ := c.setting.zones.cover x hx
  have split := (mem_union.mp hz).elim ((c.final.pairs z).left.split x)
    ((c.final.pairs z).right.split x)
  have low := (abs_le.mp split).1
  rw [eq] at low
  have nn : 0 ≤ 64 * ((Real.log d)^2 / (t * γ)) := by
    have := c.setting.tp
    have := c.setting.scale.gp
    positivity
  rw [c.paired_degree x hx]
  linarith only [low, nn]

end
end MultiTotal.Stage

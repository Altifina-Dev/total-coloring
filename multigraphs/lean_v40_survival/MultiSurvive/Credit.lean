import MultiLate.Remaining

/-! A deleted reserve name reduces the residual degree by the same
amount as the marked degree. At live vertices the initial restriction
loses no incidence, while at paired vertices the lost virtual degree
is accounted for separately. -/

namespace MultiTotal.Stage

open Finset Graph TotalColoring.Host Protect Walk
open scoped Classical
noncomputable section

theorem compensation_mono {V E : Type} [DecidableEq E] (G : Graph V E)
    {D Y : Finset E} (R : Finset E) (x : V) (sub : D ⊆ Y) {p : ℕ} {a : ℝ}
    (h : a ≤ (p:ℝ) - (G.star Y x).card + (G.star (R ∩ Y) x).card) :
    a ≤ (p:ℝ) - (G.star D x).card + (G.star (R ∩ D) x).card := by
  have split (T : Finset E) :
      ((G.star (T \ R) x).card:ℝ) + (G.star (R ∩ T) x).card = (G.star T x).card := by
    rw [inter_comm,← Nat.cast_add,Factor.retained]
  have sub' : G.star (D \ R) x ⊆ G.star (Y \ R) x := by
    refine filter_subset_filter _ fun e he => ?_
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩
  have le : ((G.star (D \ R) x).card:ℝ) ≤ (G.star (Y \ R) x).card :=
    Nat.cast_le.mpr (card_le_card sub')
  linarith only [h,split D,split Y,le]

variable {V E I K : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype K]
    {G : Graph V E} {P : Parts I V} {d N r j k p : ℕ} {Q : G.PadGraphs P N d}
    {γ η t θ ε κ δ : ℝ} {F : Finset E} {R R' : Finset (G.padHost P Q).EdgeType}

local notation "H" => G.padHost P Q
local notation "X" => active G P N d
local notation "H₀" => induced (H) (X)
local notation "M" => narrow (H) (X) R

variable {A B : K → Finset (↥(active G P N d))} {S : Finset (↥(active G P N d))}
    {Z : Fin r → Finset (↥((G.padHost P Q).inside (active G P N d)))}
    {paint : ↥(active G P N d) → Option (Fin r)}

theorem Common.live_or_pair (c : Common G P Q A B S R R' F θ η γ t ε j k r)
    (v : ↥(X)) : v ∈ S ∨
      ∃ i, P.opposite i ≠ i ∧ ∃ x ∈ P.part i, v = original G P N d x := by
  by_cases hv : v ∈ S
  · exact Or.inl hv
  right
  have off : v.val ∉ live G P N d := by
    rw [← c.setting.live_eq]
    intro hit
    obtain ⟨w,hw,eq⟩ := mem_map.mp hit
    exact hv ((show w = v from Subtype.ext eq) ▸ hw)
  have old := ((mem_active G P).mp v.property).resolve_left off
  rcases v with ⟨x|a,h⟩
  · by_contra no
    apply off
    refine (mem_live G P).mpr fun i hi => ?_
    by_contra ne
    exact no ⟨i,ne,x,(block_iff G P N d x i).mp ((block_pad G P _ _).mp hi),rfl⟩
  · cases old

theorem Common.paired_credit (c : Common G P Q A B S R R' F θ η γ t ε j k r)
    {i : I} (hi : P.opposite i ≠ i) {x : V} (hx : x ∈ P.part i) :
    (k:ℝ) - 1 ≤ (((H₀).star (M) (original G P N d x)).card:ℝ) +
      virtualCount G P Q R' x := by
  have inside : Sum.inl x ∈ padSet (G.padEmbed P N d) i :=
    (block_pad G P _ _).mpr (block_original G P N d hx)
  have eq := real_virtual_card G P Q R' x
  rw [c.first.paired i hi _ inside,← paired_narrow_card G P Q c.setting.pads R hi hx
    (show (original G P N d x).val = .inl x from rfl)] at eq
  rw [eq]
  have le : k ≤ ((H).star R (.inl x)).card + 1 := by
    rcases c.first.initial (.inl x) with h | h <;> omega
  rw [sub_le_iff_le_add]
  exact_mod_cast le

omit [Fintype K] in
theorem Remaining.marked (rem : Remaining G P Q A B S R F Z paint p η κ δ) (v : ↥(X)) :
    (((H₀).star (M) v).card:ℝ) - 3*(d:ℝ)^((7:ℝ)/8) ≤
      ((H₀).star ((M) ∩ uncolored Z) v).card := by
  rw [inter_comm]
  exact rem.survive v _ (Subset.refl _)

theorem Remaining.live_compensate (rem : Remaining G P Q A B S R F Z paint p η κ δ)
    (c : Common G P Q A B S R R' F θ η γ t ε j k r) (psum : p+r = d+2)
    (v : ↥(X)) (hv : v ∈ S) :
    (k:ℝ) - (2 + 7*(d:ℝ)^((7:ℝ)/8)) ≤
      (p:ℝ) - ((H₀).star (uncolored Z) v).card +
        ((H₀).star ((M) ∩ uncolored Z) v).card := by
  have vis : v.val ∈ live G P N d := c.setting.live_eq ▸ mem_map.mpr ⟨v,hv,rfl⟩
  have low : (k:ℝ) ≤ (((H₀).star (M) v).card:ℝ) + 1 := by
    rw [live_card G P Q R v vis]
    exact_mod_cast (show k ≤ ((H).star R v.val).card + 1 by
      rcases c.first.initial v.val with h | h <;> omega)
  have bound : (((H₀).star (uncolored Z) v).card:ℝ) ≤ p := by
    have eq := rem.degree v hv
    exact_mod_cast (show ((H₀).star (uncolored Z) v).card ≤ p by split at eq <;> omega)
  linarith only [bound,low,rem.marked v,show 0 ≤ (d:ℝ)^((7:ℝ)/8) by positivity]

end
end MultiTotal.Stage
